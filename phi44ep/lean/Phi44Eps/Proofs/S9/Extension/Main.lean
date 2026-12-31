module

public import Phi44Eps.Statements.S9.Forms
import Phi44Eps.Proofs.S9.Extension.Kernel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Extension of lattice functions to `ℝ³` (paper, line 3175)

For `R ≥ 1` the extension is `(E h)(z) = R^{(3+α)/2} ∑_x h(x) κ(Rz - x)` with the interpolation kernel `κ = siteKernel 0`. A partial derivative of order at most two of `E h` is a sum of the same
kind, with a lattice difference of `h` of the same order and another bounded kernel of bounded support (`coordDeriv_extend`). This gives the bound by the amplitude of line 3076.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Phi44Eps.Proofs.LatticeExt

/-- The sites `x` with `w - x` in the cube `[-2,1]³`, which contains the support of the kernels. -/
private def box (w : Space) : Finset Site := Fintype.piFinset fun j => Finset.Icc ⌈w j - 1⌉ ⌊w j + 2⌋

private theorem mem_box {w : Space} {x : Site} : x ∈ box w ↔ ∀ j, w j - 1 ≤ x j ∧ (x j : ℝ) ≤ w j + 2 := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

private theorem card_box_le (w : Space) : (box w).card ≤ 64 := by
  have h (j : Fin 3) : (Finset.Icc ⌈w j - 1⌉ ⌊w j + 2⌋).card ≤ 4 := by
    rw [Int.card_Icc]
    have h1 : ⌊w j + 2⌋ < ⌈w j - 1⌉ + 4 := by
      rw [Int.floor_lt]
      push_cast
      linarith [Int.le_ceil (w j - 1)]
    omega
  rw [box, Fintype.card_piFinset]
  exact (Finset.prod_le_prod fun j _ => h j).trans_eq (by simp)

private theorem norm_sub_le_of_mem_box {w : Space} {x : Site} (h : x ∈ box w) : ‖siteToSpace x - w‖ ≤ 4 := by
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
private def blend (m : Fin 3 → ℕ) (g : Field) (w : Space) : ℝ := ∑ x ∈ box w, g x * siteKernel m (w - siteToSpace x)

private theorem blend_eq (m : Fin 3 → ℕ) (g : Field) {w : Space} {s : Finset Site} (hs : box w ⊆ s) :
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

private theorem blend_contDiff (m : Fin 3 → ℕ) (g : Field) : ContDiff ℝ ∞ (blend m g) := by
  refine contDiff_iff_contDiffAt.2 fun w => ContDiffAt.congr_of_eventuallyEq ?_ (blend_eventuallyEq m g w)
  exact (ContDiff.sum fun x _ => contDiff_const.mul ((siteKernel_contDiff m).comp (contDiff_id.sub contDiff_const))).contDiffAt

private theorem siteToSpace_add_single (x : Site) (i : Fin 3) :
    siteToSpace (x + Pi.single i 1) = siteToSpace x + EuclideanSpace.single i 1 := by
  ext j
  by_cases h : j = i <;> simp [siteToSpace, Pi.single_apply, h]

/-- The derivative of a blend is the blend of the lattice difference (summation by parts). -/
private theorem blend_fderiv {m : Fin 3 → ℕ} {i : Fin 3} (hm : m i ≤ 1) (g : Field) (w : Space) :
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

private theorem blend_site (g : Field) (x : Site) : blend 0 g (siteToSpace x) = g x := by
  have hx : x ∈ box (siteToSpace x) := mem_box.2 fun j => by
    have : siteToSpace x j = x j := rfl
    constructor <;> linarith
  rw [blend, Finset.sum_eq_single_of_mem x hx]
  · rw [← siteToSpace_sub, siteKernel_site, ite_eq_left (sub_self x), mul_one]
  · intro y _ hy
    rw [← siteToSpace_sub, siteKernel_site, ite_eq_right (sub_ne_zero.2 hy.symm), mul_zero]

/-! ### The extension -/

/-- `(E h)(z) = R^{(3+α)/2} ∑_x h(x) κ(Rz - x)`. -/
private def extend (ε R : ℝ) : Field →ₗ[ℝ] (Space → ℝ) where
  toFun h z := R ^ ((3 + alphaExp ε) / 2) * blend 0 h (R • z)
  map_add' h k := by
    funext z
    simp only [blend, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c h := by
    funext z
    simp only [blend, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
    exact mul_left_comm _ _ _

private theorem extend_contDiff (ε R : ℝ) (h : Field) : ContDiff ℝ ∞ (extend ε R h) :=
  contDiff_const.mul ((blend_contDiff 0 h).comp (contDiff_id.const_smul R : ContDiff ℝ ∞ fun z : Space => R • z))

private theorem coordDeriv_succ {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) {k : ℕ} (i : Fin (k + 1) → Fin 3) (z : Space) :
    coordDeriv i f z = fderiv ℝ (coordDeriv (Fin.tail i) f) z (EuclideanSpace.single (i 0) 1) :=
  DifferentiableAt.iteratedFDeriv_succ_apply_left' (hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top k) z)

/-- The orders of the derivatives in the three directions, for the list of directions `i`. -/
private def orders {k : ℕ} (i : Fin k → Fin 3) (j : Fin 3) : ℕ := (List.ofFn i).count j

/-- The derivatives of order at most two of the extension: blends of the lattice differences of the same order. -/
private theorem coordDeriv_extend (ε R : ℝ) (h : Field) : ∀ {k : ℕ} (_ : k ≤ 2) (i : Fin k → Fin 3) (z : Space),
    coordDeriv i (extend ε R h) z =
      R ^ ((3 + alphaExp ε) / 2) * R ^ k * blend (orders i) (iteratedLatticeDiff (List.ofFn i) h) (R • z)
  | 0, _, i, z => by
    have h0 : orders i = 0 := by funext j; simp [orders]
    rw [h0, List.ofFn_zero, pow_zero, mul_one]
    rfl
  | k + 1, hk, i, z => by
    have IH : coordDeriv (Fin.tail i) (extend ε R h) = fun z =>
        R ^ ((3 + alphaExp ε) / 2) * R ^ k * blend (orders (Fin.tail i)) (iteratedLatticeDiff (List.ofFn (Fin.tail i)) h) (R • z) :=
      funext fun z => coordDeriv_extend ε R h (by omega) (Fin.tail i) z
    have hl : List.ofFn i = i 0 :: List.ofFn (Fin.tail i) := List.ofFn_succ
    have ho : orders i = orders (Fin.tail i) + Pi.single (i 0) 1 := by
      funext j
      rw [orders, hl, List.count_cons, Pi.add_apply, Pi.single_apply, orders]
      simp only [beq_iff_eq, @eq_comm _ (i 0) j]
    have hm : orders (Fin.tail i) (i 0) ≤ 1 := by
      refine List.count_le_length.trans ?_
      rw [List.length_ofFn]
      omega
    have hd := ((blend_contDiff (orders (Fin.tail i)) (iteratedLatticeDiff (List.ofFn (Fin.tail i)) h)).differentiable
      (by simp) (R • z)).hasFDerivAt
    have hc : HasFDerivAt (fun z : Space => R • z) (R • ContinuousLinearMap.id ℝ Space) z := (hasFDerivAt_id z).const_smul R
    have hf : HasFDerivAt (fun z : Space => R ^ ((3 + alphaExp ε) / 2) * R ^ k *
        blend (orders (Fin.tail i)) (iteratedLatticeDiff (List.ofFn (Fin.tail i)) h) (R • z)) _ z := (hd.comp z hc).const_mul _
    rw [coordDeriv_succ (extend_contDiff ε R h), IH, hf.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    rw [blend_fderiv hm, ho, hl, pow_succ]
    simp only [iteratedLatticeDiff, List.foldr_cons]
    ring

/-! ### Bounds -/

private theorem isSource_latticeDiff {h : Field} (hh : IsSource h) (i : Fin 3) : IsSource (latticeDiff i h) := by
  obtain ⟨a, ha⟩ := hh
  have ha0 : 0 ≤ a := by simpa [siteNorm_eq] using (abs_nonneg _).trans (ha 0)
  refine ⟨3 * a, fun x => ?_⟩
  have h1 := ha (x + Pi.single i 1)
  have h2 := ha x
  have h3 : siteNorm (x + Pi.single i 1) ≤ siteNorm x + 1 := by
    rw [siteNorm, siteNorm, siteToSpace_add_single]
    exact (norm_add_le _ _).trans_eq (by simp)
  have h4 : 0 ≤ a * siteNorm x := mul_nonneg ha0 (norm_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left h3 ha0
  rw [pow_one] at h1 h2 ⊢
  refine (abs_sub _ _).trans ?_
  linarith

private theorem isSource_iterated {h : Field} (hh : IsSource h) : ∀ l : List (Fin 3), IsSource (iteratedLatticeDiff l h)
  | [] => hh
  | i :: l => isSource_latticeDiff (isSource_iterated hh l) i

private theorem isSource_const_mul {h : Field} (hh : IsSource h) (c : ℝ) : IsSource fun x => c * h x := by
  obtain ⟨a, ha⟩ := hh
  refine ⟨|c| * a, fun x => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha x) (abs_nonneg c)

/-- The amplitude of line 3076 bounds the lattice differences of order at most two. -/
private theorem diff_le_amplitude {h : Field} (hh : IsSource h) (ε : ℝ) {R : ℝ} (hR : 0 < R) (y : Space) {k : ℕ} (hk : k ≤ 2) (i : Fin k → Fin 3) (x : Site) :
    R ^ ((3 + alphaExp ε) / 2) * R ^ k * |iteratedLatticeDiff (List.ofFn i) h x| ≤ differenceAmplitude ε R y h * (1 + ‖siteToSpace x - y‖ / R) := by
  have hs : IsSource fun x => R ^ k * iteratedLatticeDiff (List.ofFn i) h x := isSource_const_mul (isSource_iterated hh _) _
  have h1 : 0 < 1 + ‖siteToSpace x - y‖ / R := by positivity
  have h2 := (div_le_iff₀ h1).1 (le_ciSup (hs.bddAbove ε hR y) x)
  have h3 : sourceAmplitude ε R y (fun x => R ^ k * iteratedLatticeDiff (List.ofFn i) h x) ≤ differenceAmplitude ε R y h :=
    le_ciSup (f := fun p : (k : Fin 3) × (Fin k → Fin 3) => sourceAmplitude ε R y fun z => R ^ (p.1 : ℕ) * iteratedLatticeDiff (List.ofFn p.2) h z)
      (Set.finite_range _).bddAbove ⟨⟨k, by omega⟩, i⟩
  rw [abs_mul, abs_of_nonneg (pow_nonneg hR.le k), ← mul_assoc] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right h3 h1.le)

private theorem differenceAmplitude_nonneg (ε : ℝ) {R : ℝ} (hR : 0 < R) (y : Space) (h : Field) : 0 ≤ differenceAmplitude ε R y h :=
  Real.iSup_nonneg fun _ => amplitudeFrom_nonneg hR fun _ => norm_nonneg _

private theorem coordDeriv_extend_le {M : ℝ} (hM : 1 ≤ M) (hK : ∀ m u, |siteKernel m u| ≤ M) {h : Field} (hh : IsSource h) (ε : ℝ) {R : ℝ} (hR : 1 ≤ R)
    (a : Space) {k : ℕ} (hk : k ≤ 2) (i : Fin k → Fin 3) (z : Space) :
    |coordDeriv i (extend ε R h) z| ≤ 320 * M * differenceAmplitude ε R (R • a) h * (1 + ‖z - a‖) := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hA := differenceAmplitude_nonneg ε hR0 (R • a) h
  let A := differenceAmplitude ε R (R • a) h
  let s := R ^ ((3 + alphaExp ε) / 2) * R ^ k
  have hs : 0 ≤ s := by positivity
  have hterm (x : Site) (hx : x ∈ box (R • z)) :
      s * |iteratedLatticeDiff (List.ofFn i) h x * siteKernel (orders i) (R • z - siteToSpace x)| ≤ 5 * M * A * (1 + ‖z - a‖) := by
    have h1 := diff_le_amplitude hh ε hR0 (R • a) hk i x
    have h2 : ‖siteToSpace x - R • a‖ / R ≤ 4 + ‖z - a‖ := by
      rw [div_le_iff₀ hR0]
      have h3 := norm_sub_le_norm_sub_add_norm_sub (siteToSpace x) (R • z) (R • a)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR0.le] at h3
      linarith [norm_sub_le_of_mem_box hx]
    have h4 : s * |iteratedLatticeDiff (List.ofFn i) h x| ≤ A * (5 * (1 + ‖z - a‖)) :=
      h1.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (z - a)]) hA)
    rw [abs_mul, ← mul_assoc]
    refine (mul_le_mul h4 (hK _ _) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  rw [coordDeriv_extend ε R h hk, abs_mul, abs_of_nonneg hs]
  calc s * |blend (orders i) (iteratedLatticeDiff (List.ofFn i) h) (R • z)|
      ≤ s * ∑ x ∈ box (R • z), |iteratedLatticeDiff (List.ofFn i) h x * siteKernel (orders i) (R • z - siteToSpace x)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hs
    _ ≤ ∑ _x ∈ box (R • z), 5 * M * A * (1 + ‖z - a‖) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
    _ = (box (R • z)).card * (5 * M * A * (1 + ‖z - a‖)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 64 * (5 * M * A * (1 + ‖z - a‖)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_box_le (R • z)) (by positivity)
    _ = _ := by ring

private theorem measurable_iterated (x : Site) (l : List (Fin 3)) : Measurable fun h : Field => iteratedLatticeDiff l h x := by
  induction l generalizing x with
  | nil => exact measurable_pi_apply x
  | cons i l IH => exact (IH (x + Pi.single i 1)).sub (IH x)

end Phi44Eps.Proofs.LatticeExt

namespace Phi44Eps.Proofs

open LatticeExt in
/-- **Extension of lattice functions** (paper, line 3175). -/
public theorem latticeExtension : LatticeExtension.Stmt := by
  obtain ⟨M, hM, hK⟩ := siteKernel_bound
  refine ⟨320 * M, fun ε _ R hR => ⟨extend ε R, fun h => ?_, fun h hh => ⟨⟨?_, ?_⟩, fun a => ?_⟩, fun h z hz => ?_, fun k i z hk => ?_⟩⟩
  · have hR0 : 0 < R := one_pos.trans_le hR
    funext x
    change R ^ (-((3 + alphaExp ε) / 2)) * (R ^ ((3 + alphaExp ε) / 2) * blend 0 h (R • R⁻¹ • siteToSpace x)) = h x
    rw [smul_inv_smul₀ hR0.ne', blend_site, ← mul_assoc, ← Real.rpow_add hR0, neg_add_cancel, Real.rpow_zero, one_mul]
  · exact_mod_cast contDiff_infty.1 (extend_contDiff ε R h) 2
  · refine ⟨320 * M * differenceAmplitude ε R (R • 0) h, fun k hk i z => ?_⟩
    simpa only [sub_zero] using coordDeriv_extend_le hM hK hh ε hR 0 hk i z
  · refine ciSup_le fun p => ciSup_le fun z => ?_
    rw [div_le_iff₀ (by positivity)]
    exact coordDeriv_extend_le hM hK hh ε hR a (by omega) p.2 z
  · change R ^ ((3 + alphaExp ε) / 2) * blend 0 h (R • z) = 0
    rw [blend, Finset.sum_eq_zero, mul_zero]
    intro x hx
    rw [hz x ((norm_sub_le_of_mem_box hx).trans (by linarith)), zero_mul]
  · simp only [coordDeriv_extend ε R _ hk, blend]
    exact (Finset.measurable_sum _ fun x _ => (measurable_iterated x _).mul_const _).const_mul _

end Phi44Eps.Proofs
