module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.M2.Statements.Contraction

/-!
# YMFlow.Lib.Gaussian.PJ2

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M2.Proofs.GaussAverage.Var`: `isProb_of_field`
-/

@[expose] public section

section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace YMFlow.Lib.Gaussian

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- The law of a centred Gaussian field is a probability. -/
theorem isProb_of_field {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} (hZ : IsCentredGaussianField P Z Γ) :
    IsProbabilityMeasure P := by
  obtain ⟨hPSD, hmap⟩ := hZ.2 0 ![]
  have hmeas := measurable_coordVec hZ.1 (![] : Fin 0 → Link ℤ)
  constructor
  have h1 := congrArg (fun μ : Measure _ => μ Set.univ) hmap
  rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ] at h1
  rw [h1]
  have : IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 0 × LieIdx N))
    (covMatGen Γ (![] : Fin 0 → Link ℤ))) := inferInstance
  exact measure_univ

end YMFlow.Lib.Gaussian
end
end
