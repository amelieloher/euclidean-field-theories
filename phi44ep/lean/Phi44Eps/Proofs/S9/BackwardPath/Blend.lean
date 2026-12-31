module

public import Phi44Eps.Statements.S9.Amplitude
public import Phi44Eps.Proofs.S9.Extension.Kernel
public import Phi44Eps.Proofs.S10.Calculus.Tests
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Interpolation of lattice functions

The interpolation `∑_x g(x) κ(w - x)` of a function `g` on `ℤ³` with the kernel `κ = siteKernel 0` of `S9/Extension/Kernel.lean`. The lemmas are those of `S9/Extension/Main.lean`, where they are private. A partial derivative of order at
most two is a sum of the same kind with the lattice difference of `g` of the same order (`coordDeriv_blend`), so it is bounded by the largest difference near the point (`jet_blend_le`). In the paper's Lemma 9.11 this gives the function
`f_r` on `ℝ³` for the path on `ℤ³` (`paper/phi44eps.tex`, lines 3175 and 3240).
-/

public noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Phi44Eps.Proofs.BackPath

open LatticeExt

/-- The sites `x` with `w - x` in the cube `[-2,1]³`, which contains the support of the kernels. -/
@[expose] def box (w : Space) : Finset Site := Fintype.piFinset fun j => Finset.Icc ⌈w j - 1⌉ ⌊w j + 2⌋

theorem mem_box {w : Space} {x : Site} : x ∈ box w ↔ ∀ j, w j - 1 ≤ x j ∧ (x j : ℝ) ≤ w j + 2 := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

theorem card_box_le (w : Space) : (box w).card ≤ 64 := by
  have h (j : Fin 3) : (Finset.Icc ⌈w j - 1⌉ ⌊w j + 2⌋).card ≤ 4 := by
    rw [Int.card_Icc]
    have h1 : ⌊w j + 2⌋ < ⌈w j - 1⌉ + 4 := by
      rw [Int.floor_lt]
      push_cast
      linarith [Int.le_ceil (w j - 1)]
    omega
  rw [box, Fintype.card_piFinset]
  exact (Finset.prod_le_prod fun j _ => h j).trans_eq (by simp)

theorem norm_sub_le_of_mem_box {w : Space} {x : Site} (h : x ∈ box w) : ‖siteToSpace x - w‖ ≤ 4 := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have h1 (j : Fin 3) : ‖(siteToSpace x - w) j‖ ^ 2 ≤ 4 := by
    have h2 := mem_box.1 h j
    have h3 : (siteToSpace x - w) j = x j - w j := rfl
    rw [h3, Real.norm_eq_abs, sq_abs]
    nlinarith only [h2.1, h2.2]
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  norm_num

/-- `∑_x g(x) K(w - x)`, for the kernel `K = siteKernel m`. -/
@[expose] def blend (m : Fin 3 → ℕ) (g : Field) (w : Space) : ℝ := ∑ x ∈ box w, g x * siteKernel m (w - siteToSpace x)

theorem blend_eq (m : Fin 3 → ℕ) (g : Field) {w : Space} {s : Finset Site} (hs : box w ⊆ s) :
    blend m g w = ∑ x ∈ s, g x * siteKernel m (w - siteToSpace x) := by
  refine Finset.sum_subset hs fun x _ hx => ?_
  rw [mem_box] at hx
  push Not at hx
  obtain ⟨j, hj⟩ := hx
  have h3 : (w - siteToSpace x) j = w j - x j := rfl
  rw [siteKernel_eq_zero m j, mul_zero]
  rw [h3]
  by_cases h : w j - 1 ≤ x j
  · exact Or.inl (by linarith [hj h])
  · exact Or.inr (by linarith)

/-- The sites near `w` with a margin of one: this set contains `box w'` for all `w'` near `w`, also after a shift by a unit vector. -/
private def bigBox (w : Space) : Finset Site := Fintype.piFinset fun j => Finset.Icc ⌈w j - 2⌉ ⌊w j + 4⌋

private theorem mem_bigBox {w : Space} {x : Site} : x ∈ bigBox w ↔ ∀ j, w j - 2 ≤ x j ∧ (x j : ℝ) ≤ w j + 4 := by
  simp only [bigBox, Fintype.mem_piFinset, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

private theorem blend_eventuallyEq (m : Fin 3 → ℕ) (g : Field) (w : Space) :
    blend m g =ᶠ[𝓝 w] fun v => ∑ x ∈ bigBox w, g x * siteKernel m (v - siteToSpace x) := by
  filter_upwards [Metric.ball_mem_nhds w one_pos] with v hv
  refine blend_eq m g fun x hx => mem_bigBox.2 fun j => ?_
  have h1 := mem_box.1 hx j
  have h2 : |v j - w j| < 1 := (PiLp.norm_apply_le (v - w) j).trans_lt (by rwa [Metric.mem_ball, dist_eq_norm] at hv)
  rw [abs_lt] at h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem blend_contDiff (m : Fin 3 → ℕ) (g : Field) : ContDiff ℝ ∞ (blend m g) := by
  refine contDiff_iff_contDiffAt.2 fun w => ContDiffAt.congr_of_eventuallyEq ?_ (blend_eventuallyEq m g w)
  exact (ContDiff.sum fun x _ => contDiff_const.mul ((siteKernel_contDiff m).comp (contDiff_id.sub contDiff_const))).contDiffAt

theorem siteToSpace_add_single (x : Site) (i : Fin 3) :
    siteToSpace (x + Pi.single i 1) = siteToSpace x + EuclideanSpace.single i 1 := by
  ext j
  by_cases h : j = i <;> simp [siteToSpace, Pi.single_apply, h]

/-- The derivative of a blend is the blend of the lattice difference (summation by parts). -/
theorem blend_fderiv {m : Fin 3 → ℕ} {i : Fin 3} (hm : m i ≤ 1) (g : Field) (w : Space) :
    fderiv ℝ (blend m g) w (EuclideanSpace.single i 1) = blend (m + Pi.single i 1) (latticeDiff i g) w := by
  let e : Space := EuclideanSpace.single i 1
  let K := siteKernel (m + Pi.single i 1)
  have hd (x : Site) : HasFDerivAt (fun v => g x * siteKernel m (v - siteToSpace x))
      (g x • fderiv ℝ (siteKernel m) (w - siteToSpace x)) w := by
    have h1 := ((siteKernel_contDiff m).differentiable (by simp) (w - siteToSpace x)).hasFDerivAt
    exact (h1.comp w ((hasFDerivAt_id w).sub_const (siteToSpace x))).const_mul (g x)
  have h1 : fderiv ℝ (blend m g) w e = ∑ x ∈ bigBox w, g x * (K (w - siteToSpace x + e) - K (w - siteToSpace x)) := by
    rw [(blend_eventuallyEq m g w).fderiv_eq, (HasFDerivAt.fun_sum fun x _ => hd x).fderiv, sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_apply, smul_eq_mul, siteKernel_fderiv hm]
  have hbox : box w ⊆ bigBox w := fun x hx => mem_bigBox.2 fun j => by
    have := mem_box.1 hx j
    constructor <;> linarith [this.1, this.2]
  have h2 : ∑ x ∈ bigBox w, g x * K (w - siteToSpace x + e) = blend (m + Pi.single i 1) (fun x => g (x + Pi.single i 1)) w := by
    have hs : box w ⊆ (bigBox w).map (Equiv.subRight (Pi.single i 1 : Site)).toEmbedding := fun x hx => by
      refine Finset.mem_map.2 ⟨x + Pi.single i 1, mem_bigBox.2 fun j => ?_, by simp⟩
      have := mem_box.1 hx j
      rw [Pi.add_apply, Int.cast_add]
      by_cases h : j = i
      · subst h
        rw [Pi.single_eq_same, Int.cast_one]
        constructor <;> linarith [this.1, this.2]
      · rw [Pi.single_eq_of_ne h, Int.cast_zero]
        constructor <;> linarith [this.1, this.2]
    rw [blend_eq _ _ hs, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h3 : siteToSpace x = siteToSpace (x - Pi.single i 1) + e := by
      rw [← siteToSpace_add_single, sub_add_cancel]
    simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply, sub_add_cancel]
    rw [h3, sub_add_eq_sub_sub, sub_add_cancel]
  change fderiv ℝ (blend m g) w e = _
  rw [h1]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h2, ← blend_eq (m + Pi.single i 1) g hbox, blend, blend, blend, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => (sub_mul _ _ _).symm

theorem blend_site (g : Field) (x : Site) : blend 0 g (siteToSpace x) = g x := by
  have hx : x ∈ box (siteToSpace x) := mem_box.2 fun j => by
    have : siteToSpace x j = x j := rfl
    constructor <;> linarith
  rw [blend, Finset.sum_eq_single_of_mem x hx]
  · rw [← siteToSpace_sub, siteKernel_site, ite_eq_left (sub_self x), mul_one]
  · intro y _ hy
    rw [← siteToSpace_sub, siteKernel_site, ite_eq_right (sub_ne_zero.2 hy.symm), mul_zero]

/-! ### Derivatives of order at most two -/

/-- The orders of the derivatives in the three directions, for the list of directions `i`. -/
@[expose] def orders {k : ℕ} (i : Fin k → Fin 3) (j : Fin 3) : ℕ := (List.ofFn i).count j

theorem coordDeriv_succ {n : ℕ∞} {f : Space → ℝ} (hf : ContDiff ℝ n f) {k : ℕ} (hk : k < n) (i : Fin (k + 1) → Fin 3) (z : Space) :
    coordDeriv i f z = fderiv ℝ (coordDeriv (Fin.tail i) f) z (EuclideanSpace.single (i 0) 1) :=
  DifferentiableAt.iteratedFDeriv_succ_apply_left' (hf.differentiable_iteratedFDeriv (by exact_mod_cast hk) z)

/-- The derivatives of order at most two of the interpolation are blends of the lattice differences of the same order. -/
theorem coordDeriv_blend (h : Field) : ∀ {k : ℕ} (_ : k ≤ 2) (i : Fin k → Fin 3) (z : Space), coordDeriv i (blend 0 h) z = blend (orders i) (iteratedLatticeDiff (List.ofFn i) h) z
  | 0, _, i, z => by
    have h0 : orders i = 0 := by funext j; simp [orders]
    rw [h0, List.ofFn_zero]
    rfl
  | k + 1, hk, i, z => by
    have IH : coordDeriv (Fin.tail i) (blend 0 h) = blend (orders (Fin.tail i)) (iteratedLatticeDiff (List.ofFn (Fin.tail i)) h) :=
      funext fun z => coordDeriv_blend h (by omega) (Fin.tail i) z
    have hl : List.ofFn i = i 0 :: List.ofFn (Fin.tail i) := List.ofFn_succ
    have ho : orders i = orders (Fin.tail i) + Pi.single (i 0) 1 := by
      funext j
      rw [orders, hl, List.count_cons, Pi.add_apply, Pi.single_apply, orders]
      simp only [beq_iff_eq, @eq_comm _ (i 0) j]
    have hm : orders (Fin.tail i) (i 0) ≤ 1 := by
      refine List.count_le_length.trans ?_
      rw [List.length_ofFn]
      omega
    rw [coordDeriv_succ (n := ⊤) (blend_contDiff 0 h) (WithTop.coe_lt_top k), IH, blend_fderiv hm, ho, hl]
    rfl

/-- Bounds for the partial derivatives give operator norms. (From `Phi44Eps/Proofs/S10/Calculus/Tests.lean`.) -/
theorem norm_iteratedFDeriv_le {k : ℕ} {f : Space → ℝ} {z : Space} {A : ℝ} (h : ∀ i : Fin k → Fin 3, |coordDeriv i f z| ≤ A) : ‖iteratedFDeriv ℝ k f z‖ ≤ 3 ^ k * A := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (h fun _ => 0)
  let L := iteratedFDeriv ℝ k f z
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change ‖L‖ ≤ _
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hrepr (i : Fin k) : (∑ j, ((v i) j) • e j) = v i := by
    simpa only [e, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] using e.sum_repr (v i)
  have heval (j : Fin k → Fin 3) : ‖L (fun i => e (j i))‖ ≤ A := by
    simpa only [L, e, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, Real.norm_eq_abs, coordDeriv] using h j
  have hv : L v = ∑ j : Fin k → Fin 3, (∏ i, (v i) (j i)) * L (fun i => e (j i)) := by
    calc
      L v = L.toMultilinearMap (fun i => ∑ j, (v i) j • e j) := by simp only [hrepr]; rfl
      _ = _ := by
        rw [L.toMultilinearMap.map_sum]
        simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
        rfl
  calc
    ‖L v‖ ≤ ∑ j : Fin k → Fin 3, ‖(∏ i, (v i) (j i)) * L (fun i => e (j i))‖ := by
      rw [hv]
      exact norm_sum_le _ _
    _ ≤ ∑ _j : Fin k → Fin 3, (∏ i, ‖v i‖) * A := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, norm_prod]
      exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => PiLp.norm_apply_le (v i) (j i)) (heval j) (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      ring

/-- The operator norms bound the partial derivatives. -/
theorem abs_coordDeriv_le {k : ℕ} (i : Fin k → Fin 3) (f : Space → ℝ) (z : Space) : |coordDeriv i f z| ≤ ‖iteratedFDeriv ℝ k f z‖ := by
  have h := (iteratedFDeriv ℝ k f z).le_opNorm fun j => EuclideanSpace.single (i j) (1 : ℝ)
  simpa [coordDeriv] using h

/-- The derivatives of the interpolation are bounded by the differences near the point. -/
theorem exists_jet_blend_le : ∃ M : ℝ, 1 ≤ M ∧ ∀ (h : Field) {k : ℕ}, k ≤ 2 → ∀ (z : Space) (A : ℝ), (∀ (i : Fin k → Fin 3) (x : Site), ‖siteToSpace x - z‖ ≤ 4 → |iteratedLatticeDiff (List.ofFn i) h x| ≤ A) →
    ‖iteratedFDeriv ℝ k (blend 0 h) z‖ ≤ M * A := by
  obtain ⟨M, hM, hK⟩ := siteKernel_bound
  refine ⟨9 * (64 * M), by linarith, fun h k hk z A hA => ?_⟩
  have h1 (i : Fin k → Fin 3) : |coordDeriv i (blend 0 h) z| ≤ 64 * (A * M) := by
    have hne : z ∈ (univ : Set Space) := mem_univ z
    rw [coordDeriv_blend h hk]
    have h2 : ∀ x ∈ box z, |iteratedLatticeDiff (List.ofFn i) h x * siteKernel (orders i) (z - siteToSpace x)| ≤ A * M := fun x hx => by
      have h3 := hA i x (norm_sub_le_of_mem_box hx)
      rw [abs_mul]
      exact mul_le_mul h3 (hK _ _) (abs_nonneg _) ((abs_nonneg _).trans h3)
    rcases (box z).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exfalso
      have h4 : (fun j => ⌊z j⌋ : Site) ∈ box z := mem_box.2 fun j => ⟨by linarith [Int.lt_floor_add_one (z j)], by linarith [Int.floor_le (z j)]⟩
      rw [he] at h4
      exact absurd h4 (Finset.notMem_empty _)
    · have h5 : 0 ≤ A * M := (abs_nonneg _).trans (h2 x hx)
      calc _ ≤ ∑ x ∈ box z, |iteratedLatticeDiff (List.ofFn i) h x * siteKernel (orders i) (z - siteToSpace x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ box z, A * M := Finset.sum_le_sum h2
        _ = (box z).card * (A * M) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_box_le z) h5
  have h6 : 0 ≤ 64 * (A * M) := (abs_nonneg _).trans (h1 fun _ => 0)
  calc _ ≤ 3 ^ k * (64 * (A * M)) := norm_iteratedFDeriv_le h1
    _ ≤ 9 * (64 * (A * M)) := mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num) hk).trans_eq (by norm_num)) h6
    _ = _ := by ring

end Phi44Eps.Proofs.BackPath
