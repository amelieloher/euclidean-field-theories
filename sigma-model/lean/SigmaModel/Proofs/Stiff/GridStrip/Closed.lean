module

public import SigmaModel.Statements.Stiff.Grids
import SigmaModel.Proofs.Stiff.GridStrip.Proof
import SigmaModel.Proofs.Stiff.PredictionComparison.Proof
import SigmaModel.Proofs.Stiff.IncrementHessian.Main

/-!
# p.grad.grids, the strip bound of the output, with its inputs

P2:L2935–2940. `GridStrip.proof_of` applied to the comparison of predictions on two grids and to
the localized Hessian comparison.
-/

public section

namespace SigmaModel

/-- `p.grad.grids/strip`. -/
theorem GridStrip.proof : GridStrip.Stmt :=
  GridStrip.proof_of GridPredictionComparison.proof IncrementHessian.proof

end SigmaModel
