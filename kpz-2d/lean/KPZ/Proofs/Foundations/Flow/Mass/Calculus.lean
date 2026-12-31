module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Probability.Moments.Tilted

/-!
# Calculus of the log mass along a bounded direction

The first derivative is the mean in the normalised law. The second derivative
is the variance in its exponential tilt, as used for `FlowDerivative`.
-/

open MeasureTheory ProbabilityTheory Set

namespace KPZ.Foundations.FlowMassProof

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {u : α → ℝ} {a : ℝ}

public theorem integrable_exp_direction (hu : Measurable u) (ha : ∀ x, |u x| ≤ a) (r : ℝ) :
    Integrable (fun x => Real.exp (r * u x)) μ := by
  refine (integrable_const (Real.exp (|r| * a))).mono' (hu.const_mul r).exp.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc
    r * u x ≤ |r * u x| := le_abs_self _
    _ ≤ |r| * a := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ha x) (abs_nonneg _)

private theorem exp_direction_interior (hu : Measurable u) (ha : ∀ x, |u x| ≤ a) (r : ℝ) :
    r ∈ interior (integrableExpSet u μ) := by
  have he : integrableExpSet u μ = univ :=
    eq_univ_of_forall (integrable_exp_direction hu ha)
  simp [he]

public theorem hasDerivAt_cgf_direction (hu : Measurable u) (ha : ∀ x, |u x| ≤ a) :
    HasDerivAt (cgf u μ) (∫ x, u x ∂μ) 0 := by
  have h0 := exp_direction_interior (μ := μ) hu ha 0
  have hd := (analyticAt_cgf h0).differentiableAt.hasDerivAt
  simpa [deriv_cgf_zero h0] using hd

public theorem abs_cgf_sub_mean_le (hu : Measurable u) (ha : ∀ x, |u x| ≤ a) :
    |cgf u μ 1 - ∫ x, u x ∂μ| ≤ a ^ 2 / 2 := by
  let L := cgf u μ
  have hc : ContDiffOn ℝ (1 + 1) L (uIcc 0 1) :=
    (analyticOn_cgf.mono (fun r _ => exp_direction_interior (μ := μ) hu ha r)).contDiffOn
      (uniqueDiffOn_uIcc zero_ne_one)
  obtain ⟨r, _, hr⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := L) (n := 1) zero_ne_one hc
  have hd := hasDerivAt_cgf_direction (μ := μ) hu ha
  have hwithin : derivWithin L (uIcc 0 1) 0 = ∫ x, u x ∂μ :=
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc zero_ne_one 0 left_mem_uIcc)
  have htay : taylorWithinEval L 1 (uIcc 0 1) 0 1 = ∫ x, u x ∂μ := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, taylorWithinEval_succ, taylor_within_zero_eval]
    rw [iteratedDerivWithin_one, hwithin, show L 0 = 0 from cgf_zero]
    norm_num
  let ν := μ.tilted (r * u ·)
  let := isProbabilityMeasure_tilted (integrable_exp_direction (μ := μ) hu ha r)
  have hvar : variance u ν ≤ a ^ 2 := by
    have hh := variance_le_sq_of_bounded (μ := ν)
      (ae_of_all ν fun x => abs_le.mp (ha x)) hu.aemeasurable
    convert hh using 1
    ring
  have hr' : L 1 - (∫ x, u x ∂μ) = variance u ν / 2 := by
    rw [htay, ← variance_tilted_mul (exp_direction_interior (μ := μ) hu ha r)] at hr
    norm_num at hr
    exact hr
  change |L 1 - ∫ x, u x ∂μ| ≤ _
  rw [hr', abs_of_nonneg (div_nonneg (variance_nonneg _ _) (by norm_num))]
  exact div_le_div_of_nonneg_right hvar (by norm_num)

end KPZ.Foundations.FlowMassProof
