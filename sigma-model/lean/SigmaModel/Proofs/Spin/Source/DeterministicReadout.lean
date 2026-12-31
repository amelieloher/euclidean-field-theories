module

public import SigmaModel.Proofs.Spin.Source.DeterministicGaussian

/-!
# A deterministic output field as a free law
L3491–L3500. The same coefficient and remainder estimates apply to the
output chart, which has zero covariance.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory
open scoped Matrix

/-- The free coordinate law with zero covariance is a point mass. -/
theorem gaussianCoords_zero_covariance {I : Type} [Fintype I] [DecidableEq I]
    (u : I → ℝ) : gaussianCoords u (0 : Matrix I I ℝ) = Measure.dirac u := by
  have H := gaussianCoords_affine_image u u (0 : Matrix I I ℝ) (0 : Matrix I I ℝ)
    Matrix.PosSemidef.zero
  have h := H.symm
  simp only [Matrix.zero_mulVec, add_zero, Matrix.zero_mul, Matrix.mul_zero,
    Measure.map_const] at h
  let : IsProbabilityMeasure (gaussianCoords u (0 : Matrix I I ℝ)) := by
    unfold gaussianCoords
    infer_instance
  rw [measure_univ, one_smul] at h
  exact h

end SigmaModel.SpinSource
