module

public import KPZ.Proofs.Sec05.Gauss.RadialDivergence
public import KPZ.Proofs.Sec05.Gauss.Cutoff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
The cutoffs in the contact vector fields of Steps 1 and 2. Their derivatives
are supported away from the contact and produce bounded errors.
-/

open Filter MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

namespace KPZ

private theorem gauss_radius_pos {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    0 < gaussContactRadius ε z := by
  exact Real.sqrt_pos.2 (by positivity)

private theorem gauss_norm_le_radius (ε : ℝ) (z : Plane) :
    ‖z‖ ≤ gaussContactRadius ε z := by
  refine (Real.sqrt_sq (norm_nonneg z)).symm.trans_le (Real.sqrt_le_sqrt ?_)
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem gauss_radius_smooth {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (gaussContactRadius ε) := by
  apply contDiff_iff_contDiffAt.2
  intro z
  have H : ContDiff ℝ ∞ (fun w : Plane => ‖w‖ ^ 2 + ε ^ 2) :=
    (contDiff_norm_sq ℝ).add contDiff_const
  exact (Real.contDiffAt_sqrt (by positivity : ‖z‖ ^ 2 + ε ^ 2 ≠ 0)).comp z H.contDiffAt

private theorem gauss_direction_smooth {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (gaussContactDirection ε) :=
  ((gauss_radius_smooth hε).inv (fun x => (gauss_radius_pos hε x).ne')).smul contDiff_id

private theorem gauss_direction_norm_le {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    ‖gaussContactDirection ε z‖ ≤ 1 := by
  rw [gaussContactDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (gauss_radius_pos hε z).le), ← div_eq_inv_mul]
  exact (div_le_one₀ (gauss_radius_pos hε z)).2 (gauss_norm_le_radius ε z)

private theorem gauss_twoContact_smooth {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (gaussTwoContactField ε) := by
  have hs : ContDiff ℝ ∞ (fun p : Plane × Plane =>
      gaussContactRadius ε p.1 + gaussContactRadius ε p.2) :=
    ((gauss_radius_smooth hε).comp contDiff_fst).add ((gauss_radius_smooth hε).comp contDiff_snd)
  have hn (p : Plane × Plane) : gaussContactRadius ε p.1 + gaussContactRadius ε p.2 ≠ 0 :=
    (add_pos (gauss_radius_pos hε p.1) (gauss_radius_pos hε p.2)).ne'
  exact (hs.inv hn).smul (((gauss_direction_smooth hε).comp contDiff_fst).prodMk
    ((gauss_direction_smooth hε).comp contDiff_snd))

private theorem gauss_twoContact_norm {ε : ℝ} (hε : 0 < ε) (p : Plane × Plane) :
    ‖gaussTwoContactField ε p‖ ≤ (gaussContactRadius ε p.1 + gaussContactRadius ε p.2)⁻¹ := by
  rw [gaussTwoContactField, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr (add_nonneg (gauss_radius_pos hε _).le (gauss_radius_pos hε _).le))]
  exact mul_le_of_le_one_right (inv_nonneg.mpr
    (add_nonneg (gauss_radius_pos hε _).le (gauss_radius_pos hε _).le))
    (max_le (gauss_direction_norm_le hε p.1) (gauss_direction_norm_le hε p.2))

/-- The nonnegative reciprocal-distance weight used for a single contact. -/
@[expose] public noncomputable def gaussContactCutoff (ε : ℝ) (z : Plane) : ℝ :=
  gaussContactBump z / gaussContactRadius ε z

/-- Two-contact field multiplied by the two cutoffs. -/
@[expose] public noncomputable def gaussTwoContactCutoffField (ε : ℝ) (p : Plane × Plane) :
    Plane × Plane :=
  (gaussContactBump p.1 * gaussContactBump p.2) • gaussTwoContactField ε p

public theorem gauss_contactCutoff_smooth {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (gaussContactCutoff ε) :=
  gaussContactBump.contDiff.div (gauss_radius_smooth hε) (fun x => (gauss_radius_pos hε x).ne')

public theorem gauss_contactCutoff_nonneg {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    0 ≤ gaussContactCutoff ε z :=
  div_nonneg gaussContactBump.nonneg (gauss_radius_pos hε _).le

public theorem gauss_contactCutoff_zero (ε : ℝ) {z : Plane} (hz : 3 / 4 ≤ ‖z‖) :
    gaussContactCutoff ε z = 0 := by
  have hb : gaussContactBump z = 0 := gaussContactBump.zero_of_le_dist (by rwa [dist_zero_right])
  rw [gaussContactCutoff, hb, zero_div]

public theorem gauss_twoContactCutoff_smooth {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (gaussTwoContactCutoffField ε) :=
  ((gaussContactBump.contDiff.comp contDiff_fst).mul
    (gaussContactBump.contDiff.comp contDiff_snd)).smul (gauss_twoContact_smooth hε)

public theorem gauss_twoContactCutoff_zero (ε : ℝ) (p : Plane × Plane)
    (hp : 3 / 4 ≤ ‖p.1‖ ∨ 3 / 4 ≤ ‖p.2‖) : gaussTwoContactCutoffField ε p = 0 := by
  unfold gaussTwoContactCutoffField
  rcases hp with h | h
  · rw [gaussContactBump.zero_of_le_dist (show gaussContactBump.rOut ≤ dist p.1 0 by
      rwa [dist_zero_right]), zero_mul, zero_smul]
  · rw [gaussContactBump.zero_of_le_dist (show gaussContactBump.rOut ≤ dist p.2 0 by
      rwa [dist_zero_right]), mul_zero, zero_smul]

/-- The norm of the cutoff field is dominated by either of the two single-contact weights. -/
public theorem gauss_twoContactCutoff_norm_le {ε : ℝ} (hε : 0 < ε) (p : Plane × Plane) :
    ‖gaussTwoContactCutoffField ε p‖ ≤ min (gaussContactCutoff ε p.1) (gaussContactCutoff ε p.2) := by
  let σ := gaussContactRadius ε p.1
  let τ := gaussContactRadius ε p.2
  have hσ : 0 < σ := gauss_radius_pos hε _
  have hτ : 0 < τ := gauss_radius_pos hε _
  have H := gauss_twoContact_norm hε p
  have h₁ : 0 ≤ gaussContactBump p.1 := gaussContactBump.nonneg
  have h₂ : 0 ≤ gaussContactBump p.2 := gaussContactBump.nonneg
  have hN : ‖gaussTwoContactCutoffField ε p‖ ≤
      (gaussContactBump p.1 * gaussContactBump p.2) * (σ + τ)⁻¹ := by
    rw [gaussTwoContactCutoffField, norm_smul, Real.norm_of_nonneg (mul_nonneg h₁ h₂)]
    exact mul_le_mul_of_nonneg_left H (mul_nonneg h₁ h₂)
  apply le_min
  · refine hN.trans ?_
    have h := (mul_le_of_le_one_right h₁ gaussContactBump.le_one :
      gaussContactBump p.1 * gaussContactBump p.2 ≤ gaussContactBump p.1)
    exact (mul_le_mul h (inv_anti₀ hσ (le_add_of_nonneg_right hτ.le))
      (inv_nonneg.mpr (add_nonneg hσ.le hτ.le)) h₁).trans_eq (by rw [gaussContactCutoff, div_eq_mul_inv])
  · refine hN.trans ?_
    have h := (mul_le_of_le_one_left h₂ gaussContactBump.le_one :
      gaussContactBump p.1 * gaussContactBump p.2 ≤ gaussContactBump p.2)
    exact (mul_le_mul h (inv_anti₀ hτ (le_add_of_nonneg_left hσ.le))
      (inv_nonneg.mpr (add_nonneg hσ.le hτ.le)) h₂).trans_eq (by rw [gaussContactCutoff, div_eq_mul_inv])

private theorem gauss_bump_derivative_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Plane, ‖fderiv ℝ (gaussContactBump : Plane → ℝ) z‖ ≤ B := by
  let f := fderiv ℝ (gaussContactBump : Plane → ℝ)
  have hc : HasCompactSupport f := gaussContactBump.hasCompactSupport.fderiv ℝ
  have hn : Continuous (fun z => ‖f z‖) :=
    ((gaussContactBump.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm
  obtain ⟨B, hB⟩ := ((show IsCompact (tsupport f) from hc).image hn).bddAbove
  refine ⟨max 0 B, le_max_left _ _, fun z => ?_⟩
  by_cases hz : z ∈ tsupport f
  · exact (hB ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  · change ‖f z‖ ≤ _
    rw [show f z = 0 from image_eq_zero_of_notMem_tsupport hz, norm_zero]
    exact le_max_left _ _

private theorem gauss_bump_derivative_zero {z : Plane} (hz : ‖z‖ < 5 / 8) :
    fderiv ℝ (gaussContactBump : Plane → ℝ) z = 0 := by
  have he := gaussContactBump.eventuallyEq_one_of_mem_ball
    (by simpa only [Metric.mem_ball, dist_zero_right, gaussContactBump] using hz)
  rw [he.fderiv_eq, fderiv_one, Pi.zero_apply]

private theorem gauss_divergence_smul_normed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {B : E → E} {F : E → ℝ} {x : E}
    (hB : DifferentiableAt ℝ B x) (hF : DifferentiableAt ℝ F x) :
    gaussDivergence (fun y => F y • B y) x =
      F x * gaussDivergence B x + fderiv ℝ F x (B x) := by
  have hd : fderiv ℝ (fun y => F y • B y) x =
      F x • fderiv ℝ B x + (fderiv ℝ F x).smulRight (B x) :=
    (hF.hasFDerivAt.smul hB.hasFDerivAt).fderiv
  unfold gaussDivergence
  rw [hd]
  change LinearMap.trace ℝ E
    (F x • (fderiv ℝ B x).toLinearMap + ((fderiv ℝ F x).toLinearMap).smulRight (B x)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight]
  rfl

/-- After inserting the cutoffs, the two-contact divergence bound loses a
uniform, bounded term. -/
public theorem gauss_twoContactCutoff_divergence :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ p : Plane × Plane,
      gaussContactCutoff ε p.1 * gaussContactCutoff ε p.2 / 2 - C ≤
        gaussDivergence (gaussTwoContactCutoffField ε) p := by
  obtain ⟨B, hB, hBb⟩ := gauss_bump_derivative_bound
  refine ⟨4 * B, by positivity, ?_⟩
  intro ε hε p
  let F (p : Plane × Plane) := gaussContactBump p.1 * gaussContactBump p.2
  let V := gaussTwoContactField ε
  have hβ : Differentiable ℝ (gaussContactBump : Plane → ℝ) :=
    (gaussContactBump.contDiff (n := 1)).differentiable one_ne_zero
  have hF : DifferentiableAt ℝ F p := ((hβ p.1).comp p differentiableAt_fst).mul
    ((hβ p.2).comp p differentiableAt_snd)
  have hV := (gauss_twoContact_smooth hε).differentiable (by simp) p
  change _ ≤ gaussDivergence (fun q => F q • V q) p
  rw [gauss_divergence_smul_normed hV hF]
  have hpart (q : Plane × Plane) : fderiv ℝ F p q =
      gaussContactBump p.1 * fderiv ℝ (gaussContactBump : Plane → ℝ) p.2 q.2 +
      gaussContactBump p.2 * fderiv ℝ (gaussContactBump : Plane → ℝ) p.1 q.1 := by
    have H₁ := (hβ p.1).hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt
    have H₂ := (hβ p.2).hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt
    have H := (H₁.mul H₂).fderiv
    change fderiv ℝ F p = _ at H
    rw [H]
    rfl
  have h₀ : gaussContactCutoff ε p.1 * gaussContactCutoff ε p.2 / 2 ≤
      F p * gaussDivergence V p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (gauss_twoContact_divergence_ge hε p)
      (mul_nonneg gaussContactBump.nonneg gaussContactBump.nonneg))
    unfold gaussContactCutoff F
    exact le_of_eq (by ring)
  have herror : -(4 * B) ≤ fderiv ℝ F p (V p) := by
    by_cases hz : ‖p.1‖ < 5 / 8 ∧ ‖p.2‖ < 5 / 8
    · rw [hpart, gauss_bump_derivative_zero hz.1, gauss_bump_derivative_zero hz.2]
      simp only [zero_apply, mul_zero, add_zero]
      linarith only [hB]
    · have hrad : 5 / 8 ≤ gaussContactRadius ε p.1 + gaussContactRadius ε p.2 := by
        push Not at hz
        by_cases h : ‖p.1‖ < 5 / 8
        · exact ((hz h).trans (gauss_norm_le_radius ε p.2)).trans
            (le_add_of_nonneg_left (gauss_radius_pos hε p.1).le)
        · exact ((le_of_not_gt h).trans (gauss_norm_le_radius ε p.1)).trans
            (le_add_of_nonneg_right (gauss_radius_pos hε p.2).le)
      have hN : ‖V p‖ ≤ 2 :=
        (gauss_twoContact_norm hε p).trans ((inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 8) hrad).trans
          (by norm_num))
      have hb₁ : |fderiv ℝ (gaussContactBump : Plane → ℝ) p.1 (V p).1| ≤ 2 * B := by
        rw [← Real.norm_eq_abs]
        refine ((fderiv ℝ (gaussContactBump : Plane → ℝ) p.1).le_opNorm _).trans ?_
        rw [mul_comm (2 : ℝ)]
        exact mul_le_mul (hBb _) ((norm_fst_le _).trans hN) (norm_nonneg _) hB
      have hb₂ : |fderiv ℝ (gaussContactBump : Plane → ℝ) p.2 (V p).2| ≤ 2 * B := by
        rw [← Real.norm_eq_abs]
        refine ((fderiv ℝ (gaussContactBump : Plane → ℝ) p.2).le_opNorm _).trans ?_
        rw [mul_comm (2 : ℝ)]
        exact mul_le_mul (hBb _) ((norm_snd_le _).trans hN) (norm_nonneg _) hB
      rw [hpart]
      have h₁ : |gaussContactBump p.1 * (fderiv ℝ (gaussContactBump : Plane → ℝ) p.2) (V p).2| ≤
          2 * B := by
        rw [abs_mul, abs_of_nonneg gaussContactBump.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) gaussContactBump.le_one).trans hb₂
      have h₂ : |gaussContactBump p.2 * (fderiv ℝ (gaussContactBump : Plane → ℝ) p.1) (V p).1| ≤
          2 * B := by
        rw [abs_mul, abs_of_nonneg gaussContactBump.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) gaussContactBump.le_one).trans hb₁
      have h := (abs_add_le ..).trans (add_le_add h₁ h₂)
      linarith only [(abs_le.mp h).1]
  linarith only [h₀, herror]

