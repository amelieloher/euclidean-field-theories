module

public import Mathlib.Probability.Moments.Covariance

/-!
# Covariance for integrable products
For ProbNormalizedScore, P2:L3141–3145, L3529–3534.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.ProbScore

/-- Covariance expansion under first-moment and product integrability assumptions. -/
theorem covariance_eq_sub_of_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    covariance f g μ =
      (∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  unfold covariance
  simp_rw [sub_mul, mul_sub]
  have h₁ : Integrable (fun x => f x * g x - f x * (∫ y, g y ∂μ)) μ :=
    hfg.sub (hf.mul_const _)
  have h₂ : Integrable
      (fun x => (∫ y, f y ∂μ) * g x - (∫ y, f y ∂μ) * (∫ y, g y ∂μ)) μ :=
    (hg.const_mul _).sub (integrable_const _)
  rw [integral_sub h₁ h₂]
  rw [integral_sub hfg (hf.mul_const _),
    integral_sub (hg.const_mul _) (integrable_const _)]
  rw [integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

end SigmaModel.ProbScore
