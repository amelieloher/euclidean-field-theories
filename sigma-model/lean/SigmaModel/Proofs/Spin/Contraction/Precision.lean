module

public import SigmaModel.Defs.Obs.Edges
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Independence of the auxiliary precision for SpinCentredContraction

The Gaussian precision in L3297–L3300 depends on the covariance, even when
the realized steps use different roots.
-/

public section

namespace SigmaModel.SpinContraction

open scoped Matrix

private theorem matrix_kernel_inverse {X : Type} [Fintype X] [DecidableEq X]
    (A B : Matrix X X ℝ) (h : kerMul A B = kerOne) :
    A * B = 1 := by
  ext x y
  have hx := congrFun (congrFun h x) y
  change (∑' z, A x z * B z y) = kerOne x y at hx
  rw [tsum_fintype] at hx
  rw [Matrix.mul_apply, hx, Matrix.one_apply]
  by_cases hxy : x = y <;> simp [kerOne, hxy]

/-- Folded Gram matrices agree when their folded covariances agree. -/
theorem gram_eq_of_cov_eq {X Y : Type} [Fintype X] [DecidableEq X]
    [AddCommGroup X] [AddCommGroup Y] {O O' : StepOps X Y} {u : Fin 2 → X}
    {v : Fin 2 → Y} {c₀ c₀' : ℝ} (h : O.IsExact u v c₀) (h' : O'.IsExact u v c₀')
    (heq : O.cov = O'.cov) : O.gram u c₀ = O'.gram u c₀' := by
  let P : Matrix X X ℝ := O.cov
  let P' : Matrix X X ℝ := O'.cov
  have hP : P⁻¹ = O.gram u c₀ :=
    Matrix.inv_eq_right_inv (matrix_kernel_inverse P _ h.cov_left)
  have hP' : P'⁻¹ = O'.gram u c₀' :=
    Matrix.inv_eq_right_inv (matrix_kernel_inverse P' _ h'.cov_left)
  have hPP' : P = P' := heq
  rw [← hP, ← hP', hPP']

/-- An exact step on finite sites has positive definite covariance. -/
theorem covariance_posDef {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [AddCommGroup X] [AddCommGroup Y] {O : StepOps X Y} {u : Fin 2 → X}
    {v : Fin 2 → Y} {c₀ : ℝ} (h : O.IsExact u v c₀) :
    Matrix.PosDef (O.cov : Matrix X X ℝ) := by
  let R : Matrix (RowOf X) X ℝ := rowKer u c₀ O.root
  let Q : Matrix Y X ℝ := O.avg
  let H : Matrix X X ℝ := O.gram u c₀
  have hgram : H = Rᴴ * R + Qᴴ * Q := by
    ext x z
    simp only [H, StepOps.gram, kerMul, kerT, tsum_fintype, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    rfl
  let P : Matrix X X ℝ := O.cov
  have hp : P * H = 1 := matrix_kernel_inverse P H h.cov_left
  have hH : H.PosSemidef := by
    rw [hgram]
    exact (Matrix.posSemidef_conjTranspose_mul_self R).add
      (Matrix.posSemidef_conjTranspose_mul_self Q)
  have hi : H.PosDef := hH.posDef_iff_isUnit.mpr (IsUnit.of_mul_eq_one_right P hp)
  change P.PosDef
  rw [← Matrix.inv_eq_left_inv hp]
  exact hi.inv

end SigmaModel.SpinContraction
