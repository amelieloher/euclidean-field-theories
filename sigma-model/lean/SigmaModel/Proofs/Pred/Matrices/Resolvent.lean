module

public import SigmaModel.Statements.Pred.MatrixFacts
import Mathlib.Tactic.Abel

/-! CutResolventIdentity, P2:L2897, L2922–2925, L3240, L3288.
-/

public section

open SigmaModel.Compact SigmaModel.Pred
open scoped Matrix

namespace SigmaModel

theorem CutResolventIdentity.proof : CutResolventIdentity.Stmt := by
  intro X Y _ _ _ _ K K' Q Q' A A' hA hA' C C' P P'
  have h1 : C * A = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hA)
  have h1' : A * C = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hA)
  have h2 : A' * C' = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hA')
  constructor
  · rw [Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
  · have e1 : A * P = Q.transpose := by
      rw [show P = C * Q.transpose from rfl, ← Matrix.mul_assoc, h1', Matrix.one_mul]
    have e2 : A' * P' = Q'.transpose := by
      rw [show P' = C' * Q'.transpose from rfl, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    have e3 : A = A' - (K' - K) - (Q'.transpose * Q' - Q.transpose * Q) := by
      simp only [A, A']; abel
    rw [Matrix.mul_sub, e1]
    conv_lhs => rw [e3]
    rw [Matrix.sub_mul, Matrix.sub_mul, e2]
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_assoc]
    abel

end SigmaModel
