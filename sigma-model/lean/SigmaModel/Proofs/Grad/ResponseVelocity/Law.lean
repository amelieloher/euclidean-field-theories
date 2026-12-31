module

public import SigmaModel.Proofs.Euclid.Gibbs.Normalize

/-!
# The Euclidean Gibbs law is zero or a probability
Used for GradResponseVelocity (P2:L3203–3207): constants are integrable for the law without any
assumption on the potential.
-/

public section

open MeasureTheory

namespace SigmaModel.GradResponseVelocity

/-- For every potential the law `euclidLaw b W` is zero or a probability measure. -/
theorem isZeroOrProbabilityMeasure_euclidLaw {ι : Type} [Fintype ι] {d : ℕ} (b : ℝ)
    (W : EuclidCoords ι d → ℝ) : IsZeroOrProbabilityMeasure (euclidLaw b W) := by
  by_cases h : Integrable (fun z => Real.exp (-b * W z))
  · have := EuclidGibbs.law_probability h
    infer_instance
  · have h0 : euclidPartition b W = 0 := integral_undef h
    have hz : euclidLaw b W = 0 := by
      rw [euclidLaw, h0, inv_zero, ENNReal.ofReal_zero, zero_smul]
    rw [hz]
    infer_instance

end SigmaModel.GradResponseVelocity
