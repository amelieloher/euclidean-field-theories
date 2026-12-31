module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.Step
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments
public import SigmaModel.Defs.Spin.Auxiliary

/-!
# First and second moments of a contracted Gaussian row
L3479–L3482 and L3493–L3498. The weighted mean has the composed row,
and the centred second moment has exactly the scalar row variance
times the identity in ambient components.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

/-- The centred second coordinate moment, also for a singular Gaussian covariance. -/
theorem gaussian_coordinate_second {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (hP : P.PosSemidef) (i j : I) :
    Integrable (fun z => z i * z j) (gaussianCoords 0 P) ∧
      (∫ z, z i * z j ∂gaussianCoords 0 P) = P i j := by
  have H := WickStep.proof P i (MvPolynomial.X j) hP
  refine ⟨Homotopy.gaussian_integrable_of_growth (by fun_prop) 0 P
    (C := 1) (k := 2) (fun z => ?_), ?_⟩
  · rw [norm_mul, one_mul, pow_two]
    exact mul_le_mul ((norm_le_pi_norm z i).trans (by linarith [norm_nonneg z]))
      ((norm_le_pi_norm z j).trans (by linarith [norm_nonneg z])) (norm_nonneg _)
      (by positivity)
  · rw [show (∫ z, z i * z j ∂gaussianCoords 0 P) =
      ∫ z, z i * (MvPolynomial.X j : MvPolynomial I ℝ).eval z
        ∂gaussianCoords 0 P from by simp, H.2]
    simp [Pi.single_apply]

/-- The first coordinate moment of an affine Gaussian law. -/
theorem gaussian_coordinate_mean {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (m : I → ℝ) (i : I) :
    (∫ z, z i ∂gaussianCoords m P) = m i := by
  rw [← Homotopy.gaussian_coords_translate m P,
    integral_map (by fun_prop) (continuous_apply i).aestronglyMeasurable]
  change (∫ z, m i + z i ∂gaussianCoords 0 P) = m i
  have hi : Integrable (fun z => z i) (gaussianCoords 0 P) :=
    Homotopy.gaussian_integrable_of_growth (continuous_apply i) 0 P
      (C := 1) (k := 1) fun z => by
        simp only [one_mul, pow_one]
        exact (norm_le_pi_norm z i).trans (by linarith [norm_nonneg z])
  rw [integral_add (integrable_const _) hi, integral_const,
    Homotopy.integral_centered_coordinate, add_zero]
  simp

end SigmaModel.SpinSource
