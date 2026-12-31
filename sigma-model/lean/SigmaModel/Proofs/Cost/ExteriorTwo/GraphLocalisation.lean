module

public import SigmaModel.Statements.FormCalc.TwoLabels
public import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph energy under a change of radius
The constant-speed comparison and the conditional cutoff estimate at L4827–L4834.
Generalizes `SigmaModel/Proofs/Screen/SeparatedDual/Graph.lean` to arbitrary RCLike scalars.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.CostExteriorTwo

open Bg FormCalc

variable {t w : ℕ} {𝕜 : Type} [RCLike 𝕜]

private theorem extGraph_scale {ι : Type} [Fintype ι] {n d : ℕ}
    {ν : Measure (Config ι n)} (a b : ℝ)
    (P : WithLp 2 (FormSp 𝕜 ν d × FormSp 𝕜 ν (d + 1)))
    (hP : P ∈ extGraph 𝕜 ν (fun _ => b) d) :
    WithLp.toLp 2 (P.fst, (a : 𝕜) • P.snd) ∈ extGraph 𝕜 ν (fun _ => a * b) d := by
  let A : WithLp 2 (FormSp 𝕜 ν d × FormSp 𝕜 ν (d + 1)) →ₗ[𝕜]
      WithLp 2 (FormSp 𝕜 ν d × FormSp 𝕜 ν (d + 1)) :=
    { toFun := fun P => WithLp.toLp 2 (P.fst, (a : 𝕜) • P.snd)
      map_add' := fun P Q => by
        simp only [WithLp.add_fst, WithLp.add_snd, smul_add]
        rfl
      map_smul' := fun c P => by simp [← WithLp.toLp_smul, smul_comm (a : 𝕜) c] }
  let G := extGraph 𝕜 ν (fun _ => a * b) d
  have hA : Continuous A := by
    change Continuous fun P : WithLp 2 (FormSp 𝕜 ν d × FormSp 𝕜 ν (d + 1)) =>
      WithLp.toLp 2 (P.fst, (a : 𝕜) • P.snd)
    fun_prop
  have hclosed : IsClosed (↑(G.comap A) : Set (WithLp 2 (FormSp 𝕜 ν d × FormSp 𝕜 ν (d + 1)))) :=
    (show IsClosed (↑G : Set (WithLp 2 (FormSp 𝕜 ν d × FormSp 𝕜 ν (d + 1)))) from
      Submodule.isClosed_topologicalClosure _).preimage hA
  suffices hle : extGraph 𝕜 ν (fun _ => b) d ≤ G.comap A from hle hP
  apply Submodule.topologicalClosure_minimal _ _ hclosed
  apply Submodule.span_le.mpr
  rintro Q ⟨s, hs, ht⟩
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨s, hs, ?_⟩
  filter_upwards [ht, Lp.coeFn_smul (a : 𝕜) Q.snd.val] with q hq hsmul
  change ((a : 𝕜) • Q.snd.val) q = arr (s.ext (fun _ => a * b) q)
  rw [hsmul]
  change (a : 𝕜) • Q.snd.val q = _
  rw [hq]
  apply PiLp.ext
  intro I
  simp only [PiLp.smul_apply, smul_eq_mul, arr, WithLp.ofLp_toLp, Smooth.ext]
  simp only [Finset.mul_sum, RCLike.ofReal_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  let c : 𝕜 := (((Real.sqrt ((d + 1).factorial : ℝ))⁻¹ : ℝ) : 𝕜)
  let z := (fderiv ℝ s.toFun (ambient q) (frame q (I k))) (fun l => frame q (I (k.succAbove l)))
  change (a : 𝕜) * (c * ((-1 : 𝕜) ^ (k : ℕ) * (b : 𝕜) * z)) =
    c * ((-1 : 𝕜) ^ (k : ℕ) * ((a : 𝕜) * (b : 𝕜)) * z)
  ring

/-- Decreasing the constant speed preserves the first component and decreases the energy. -/
theorem graph_decrease {ι : Type} [Fintype ι] {n d : ℕ}
    {ν : Measure (Config ι n)} (a b : ℝ) (ha : 0 < a) (ha' : a ≤ 1)
    (P : WithLp 2 (FormSp 𝕜 ν (d + 1) × PairSp 𝕜 ν d))
    (hP : P ∈ hodgeGraph 𝕜 ν (fun _ => b) d) :
    ∃ Q ∈ hodgeGraph 𝕜 ν (fun _ => a * b) d, Q.fst = P.fst ∧ ‖Q‖ ^ 2 ≤ ‖P‖ ^ 2 := by
  let Q := WithLp.toLp 2 (P.fst, (a : 𝕜) • P.snd)
  refine ⟨Q, ⟨?_, ?_⟩, rfl, ?_⟩
  · intro R hR
    have hback := extGraph_scale a⁻¹ (a * b) R hR
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at hback
    have hp := hP.1 _ hback
    change ⟪P.snd.fst, R.fst⟫_𝕜 = ⟪P.fst, (↑a⁻¹ : 𝕜) • R.snd⟫_𝕜 at hp
    change ⟪(a : 𝕜) • P.snd.fst, R.fst⟫_𝕜 = ⟪P.fst, R.snd⟫_𝕜
    calc
      _ = (starRingEnd 𝕜) (a : 𝕜) * ⟪P.snd.fst, R.fst⟫_𝕜 :=
        inner_smul_left P.snd.fst R.fst (a : 𝕜)
      _ = _ := by
        rw [RCLike.conj_ofReal, hp, inner_smul_right P.fst R.snd (↑a⁻¹ : 𝕜),
          ← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ ha.ne', RCLike.ofReal_one, one_mul]
  · exact extGraph_scale a b _ hP.2
  · rw [WithLp.prod_norm_sq_eq_of_L2 Q, WithLp.prod_norm_sq_eq_of_L2 P]
    change ‖P.fst‖ ^ 2 + ‖(a : 𝕜) • P.snd‖ ^ 2 ≤ _
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos ha]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) ha'

private theorem bondCount_symm {Q : Finset (Site t w)} (x y : Q) :
    bondCount Subtype.val x y = bondCount Subtype.val y x :=
  Finset.sum_congr rfl fun _ _ => add_comm _ _

private theorem bondCount_row {Q : Finset (Site t w)} (x : Q) :
    ∑ y : Q, bondCount Subtype.val x y ≤ 4 := by
  classical
  have step_sum (z : Site t w) : (∑ y : Q, if y.val = z then (1 : ℝ) else 0) ≤ 1 := by
    by_cases hz : z ∈ Q
    · have he (y : Q) : y.val = z ↔ y = (⟨z, hz⟩ : Q) :=
        ⟨fun hh => Subtype.ext hh, congrArg Subtype.val⟩
      simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true, le_refl]
    · have hy (y : Q) : y.val ≠ z := fun he => hz (he ▸ y.property)
      simp [hy]
  unfold bondCount
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin 2, (2 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_add_distrib, show (2 : ℝ) = 1 + 1 by norm_num]
      apply add_le_add (step_sum _)
      simpa only [← sub_eq_iff_eq_add, eq_comm] using step_sum (x.val - step t w i)
    _ = 4 := by norm_num

private theorem bondCount_offDiag_dist {Q : Finset (Site t w)} {x y : Q}
    (hxy : (x : Site t w) ≠ y) (hc : bondCount Subtype.val x y ≠ 0) :
    siteDist x.val y.val = 1 := by
  classical
  have h : ∃ i : Fin 2, y.val = x.val + step t w i ∨ x.val = y.val + step t w i := by
    by_contra! hn
    apply hc
    simp [bondCount, (hn _).1, (hn _).2]
  obtain ⟨i, he | he⟩ := h
  · have hd := PathGeometry.dist_step_le (x.val, i)
    change siteDist x.val (x.val + step t w i) ≤ 1 at hd
    rw [← he] at hd
    have hp := mt (PathGeometry.dist_zero_iff x.val y.val).mp hxy
    omega
  · have hd := PathGeometry.dist_step_le (y.val, i)
    change siteDist y.val (y.val + step t w i) ≤ 1 at hd
    rw [← he, PathGeometry.dist_comm] at hd
    have hp := mt (PathGeometry.dist_zero_iff x.val y.val).mp hxy
    omega

private theorem bondCount_weighted_row {X : Finset (Site t w)} {h β : ℝ}
    (hβ : 0 < β) (x : X) :
    ∑ y : X, |β * bondCount Subtype.val x y * (h / √β * (h / √β))| ≤ 4 * h ^ 2 := by
  have he (y : X) : |β * bondCount Subtype.val x y * (h / √β * (h / √β))| =
      bondCount Subtype.val x y * h ^ 2 := by
    have hb : 0 ≤ bondCount Subtype.val x y := by unfold bondCount; positivity
    rw [← sq (h / √β), abs_of_nonneg (by positivity), div_pow, Real.sq_sqrt hβ.le]
    field_simp
  simp_rw [he, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (bondCount_row x) (sq_nonneg _)

private theorem cutoff_bond_bound {p : ℕ} {F : Type} [Fintype F] {D : ℝ}
    {X : Finset (Site t w)} (χ : F → (Fin (p + 1) → Site t w) → ℝ)
    (hdiff : ∀ x y, siteDist x y = 1 → ∀ l : Fin p → Site t w,
      ∑ i, (χ i (Fin.cons x l) - χ i (Fin.cons y l)) ^ 2 ≤ D ^ 2)
    (x y : X) (l : Fin p → X) (hxy : bondCount Subtype.val x y ≠ 0) :
    ∑ i, cutoffDiff (fun l => χ i (Subtype.val ∘ l)) x y l ^ 2 ≤ D ^ 2 := by
  by_cases h : x = y
  · subst y
    simpa [cutoffDiff] using sq_nonneg D
  have hd := hdiff x.val y.val (bondCount_offDiag_dist (fun he => h (Subtype.ext he)) hxy)
    (Subtype.val ∘ l)
  have hcst (z : X) : Subtype.val ∘ Fin.cons z l = Fin.cons z.val (Subtype.val ∘ l) := by
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  simpa only [cutoffDiff, hcst] using hd

private theorem cutoff_cost_le (p : ℕ) (M D h : ℝ) {a b : ℝ} (hab : a ≤ b) :
    2 * M * b + (p + 1 : ℝ) * D ^ 2 * (4 * h ^ 2) * a ≤
      (2 * M + 4 * (p + 1 : ℕ) * h ^ 2 * D ^ 2) * b := by
  calc
    _ ≤ 2 * M * b + (p + 1 : ℝ) * D ^ 2 * (4 * h ^ 2) * b :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hab (by positivity))
    _ = _ := by push_cast; ring

/-- The conditional cutoff bounds for the unweighted Gibbs laws. -/
theorem conditional_cutoffs (hcut : CutoffFamily.Stmt)
    {n t w p : ℕ} (hn : 2 ≤ n) {β h M D : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (hM : 0 ≤ M) (X : Finset (Site t w)) (η : Config (Site t w) n)
    {F : Type} [Fintype F] (χ : F → (Fin (p + 1) → Site t w) → ℝ)
    (hχ : ∀ i (σ : Equiv.Perm (Fin (p + 1))) l, χ i (l ∘ σ) = χ i l)
    (hsq : ∀ l, ∑ i, (χ i l) ^ 2 ≤ M)
    (hdiff : ∀ x y, siteDist x y = 1 → ∀ l : Fin p → Site t w,
      ∑ i, (χ i (Fin.cons x l) - χ i (Fin.cons y l)) ^ 2 ≤ D ^ 2)
    (P : WithLp 2 (FormSp 𝕜 (condLaw β X η) (p + 1) × PairSp 𝕜 (condLaw β X η) p))
    (hP : P ∈ hodgeGraph 𝕜 (condLaw β X η) (fun _ => h / √β) p) :
    ∃ Z : F → WithLp 2 (FormSp 𝕜 (condLaw β X η) (p + 1) × PairSp 𝕜 (condLaw β X η) p),
      (∀ i, Z i ∈ hodgeGraph 𝕜 (condLaw β X η) (fun _ => h / √β) p ∧
        IsLabelMul (fun l => χ i (Subtype.val ∘ l)) P.fst (Z i).fst) ∧
      ∑ i, ‖Z i‖ ^ 2 ≤ (2 * M + 4 * (p + 1 : ℕ) * h ^ 2 * D ^ 2) * ‖P‖ ^ 2 := by
  obtain ⟨c, hc⟩ := (LawInstances.proof n t w (by omega) β).1 X η
  have hlaw : condLaw β X η =
      expLaw (fun u => pairPotential β (bondCount (Subtype.val : X → Site t w))
        (exteriorField X η) u + (fun _ => c) u) := by
    simpa using hc (fun _ => 0) continuous_const
  clear hc
  generalize hν : condLaw β X η = ν at P hP hlaw ⊢
  clear hν
  subst ν
  have hhβ : 0 < h / √β := by positivity
  let Φ (i : F) (l : Fin (p + 1) → X) := χ i (Subtype.val ∘ l)
  obtain ⟨Z, hZ, hs, -⟩ := hcut 𝕜 X n p hn β (bondCount Subtype.val) (exteriorField X η)
    (fun _ => c) ∅ bondCount_symm contDiff_const (fun _ _ _ => rfl) (fun _ => h / √β)
    (fun _ => hhβ.ne') F Φ (fun i σ l => hχ i σ (Subtype.val ∘ l)) (by simp) M (D ^ 2) (4 * h ^ 2)
    hM (sq_nonneg _) (fun l => hsq _) (cutoff_bond_bound χ hdiff) (bondCount_weighted_row hβ) P hP
  refine ⟨Z, hZ, hs.trans ?_⟩
  have hnorm : ‖P.fst‖ ^ 2 ≤ ‖P‖ ^ 2 :=
    by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)
  exact cutoff_cost_le p M D h hnorm

end SigmaModel.CostExteriorTwo

