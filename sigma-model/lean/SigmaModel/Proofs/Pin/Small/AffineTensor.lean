module

public import SigmaModel.Statements.Pin.Auxiliary
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Affine
public import Mathlib.Tactic.Ring

/-! PinAffineTensor, L4478–L4483, in the angle formulation V12.
The affine Gaussian homotopy computes the skew coefficient with factor one half.
-/

public section

open scoped Matrix

namespace SigmaModel

theorem PinAffineTensor.proof : PinAffineTensor.Stmt := by
  classical
  intro I _ _ P hP M m v z i j
  have := Bg.GaussianHomotopyAffine.proof (ι := I) P M m v z hP i j
  rw [this]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

end SigmaModel
