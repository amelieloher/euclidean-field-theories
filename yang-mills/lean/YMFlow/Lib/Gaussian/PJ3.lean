module

public import YMFlow.M2.Statements.Contraction

/-!
# YMFlow.Lib.Gaussian.PJ3

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M2.Proofs.Smoothing.Law`: `multivariateGaussian_zero`
-/

@[expose] public section

section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace YMFlow.Lib.Gaussian

open YMFlow YMFlow.M2

variable {N : ℕ}

/-! ## Coordinates on a finite set -/

/-! ## The law of the coordinates -/

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)} {Γ : Kern}

/-- The Gaussian measure with the zero covariance is the Dirac mass at `0`. -/
theorem multivariateGaussian_zero {ι : Type} [Fintype ι] [DecidableEq ι] :
    multivariateGaussian (0 : EuclideanSpace ℝ ι) 0 = Measure.dirac 0 := by
  rw [multivariateGaussian, CFC.sqrt_zero, map_zero]
  simp [Measure.map_const]

/-! ## The lower bound of the covariance on free links -/

end YMFlow.Lib.Gaussian
end
end
