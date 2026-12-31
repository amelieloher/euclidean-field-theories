module

public import SigmaModel.Statements.Stiff.ClockParts
import SigmaModel.Proofs.Stiff.ScalarHessianMatrix.Symmetry

/-!
# ScalarHessianMatrix (P2:L2602–2604)

The smoothness, the rotation invariance and the scalar Hessian are the first three clauses of
`StepRegular`; the conclusion is `ScalarHessianMatrix.symm_and_sum_eq_zero`.
-/

public section

namespace SigmaModel

theorem ScalarHessianMatrix.proof : ScalarHessianMatrix.Stmt := by
  intro n hn R _ τ _ _ _ _ _ U K hτ h
  exact ScalarHessianMatrix.symm_and_sum_eq_zero (by omega) hτ h.1 h.2.1 h.2.2.1

end SigmaModel
