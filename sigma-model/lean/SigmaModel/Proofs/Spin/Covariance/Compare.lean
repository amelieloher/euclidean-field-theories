module

public import SigmaModel.Statements.Spin.CovarianceExpansion
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Comparing covariance by three expectations

The transfer of the two tests and their product at L3673–L3676.
-/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory

/-- The scalar centered covariance is the mixed second moment minus the
product of the first moments. -/
theorem scalar_covariance_eq {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f g : X → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : Integrable (fun x => f x * g x) μ) :
    spinContractedCovariance μ f g =
      (∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  let a := ∫ x, f x ∂μ
  let b := ∫ x, g x ∂μ
  unfold spinContractedCovariance
  change (∫ x, inner ℝ (f x - a) (g x - b) ∂μ) = _
  simp only [Real.inner_apply]
  have he (x : X) : (f x - a) * (g x - b) =
      ((f x * g x - b * f x) - a * g x) + a * b := by ring
  simp_rw [he]
  have h1 : Integrable (fun x => f x * g x - b * f x) μ := hfg.sub (hf.const_mul b)
  have h2 : Integrable (fun x => (f x * g x - b * f x) - a * g x) μ :=
    h1.sub (hg.const_mul a)
  rw [integral_add h2 (integrable_const _), integral_sub h1 (hg.const_mul a),
    integral_sub hfg (hf.const_mul b), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul]
  change (∫ x, f x * g x ∂μ) - b * a - a * b + a * b =
    (∫ x, f x * g x ∂μ) - a * b
  ring

end SigmaModel.SpinCovarianceProof
