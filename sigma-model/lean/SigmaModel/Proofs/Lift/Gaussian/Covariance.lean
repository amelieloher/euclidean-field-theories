module

public import SigmaModel.Statements.Lift.Gaussian
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Moments
public import SigmaModel.Proofs.Bg.Lattice.InverseSqrt.MatrixError

/-!
# LiftGaussian

The covariance in the angle formulation of L3906–L3913 is the square of the
positive inverse-root polynomial. Both angle operators kill constants as in L3948.
-/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

open Bg Bg.Homotopy

private theorem liftGaussianCov_posDef
    {I : Type} [Fintype I] [DecidableEq I] {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (H : Matrix I I ℝ) (hH : MatrixInSpectralInterval c C H) (s : ℝ) :
    (liftGaussianCov s C H).PosDef := by
  obtain ⟨_, _, _, _, _, hmatrix⟩ := InverseSqrtMatrixError.proof c C hc hcC
  let R := invSqrtMatrix C ⌈s ^ 2⌉₊ H
  have hR : R.PosDef := (hmatrix I H hH ⌈s ^ 2⌉₊).1
  have hRR := Matrix.PosDef.conjTranspose_mul_self R hR.mulVec_injective
  rw [hR.isHermitian.eq] at hRR
  exact hRR

private theorem integral_centered_coordinate_mul
    {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (i : I) (a : ℝ) :
    ∫ x, x i * a ∂gaussianCoords 0 P = 0 := by
  rw [integral_mul_const, integral_centered_coordinate, zero_mul]

theorem LiftGaussian.proof : LiftGaussian.Stmt := by
  intro c C hc hcC I _ _ H s hH
  refine ⟨liftGaussianCov_posDef hc hcC H hH s, ?_⟩
  let P := liftGaussianCov s C H
  intro m z a v
  constructor
  · change gaussianG0 P m (fun _ => a) z = 0
    funext i
    simp only [gaussianG0, integral_centered_coordinate_mul, integral_zero, Pi.zero_apply]
  · intro i j
    change gaussianG1 P m (fun _ => v) z i j = 0
    have hi := (jets_integrable (jets_proj i) 0 P).mul_const (v j)
    have hj := (jets_integrable (jets_proj j) 0 P).mul_const (v i)
    simp only [gaussianG1, wedgeCoeffs, integral_sub hi hj, integral_centered_coordinate_mul,
      sub_self, mul_zero, integral_zero]

end SigmaModel
