module

public import SigmaModel.Statements.Grad.Projection
import SigmaModel.Proofs.Grad.HistoryBlock.Main
import SigmaModel.Proofs.Grad.HistoryCoupling.Proof

/-!
# `GradHistoryCoupling` with `GradHistoryBlock` supplied (P2:L3553–3569)

`GradHistoryCoupling.proof_of` together with `GradHistoryBlock.proof` (P2:L3531–3551).
-/

public section

namespace SigmaModel

/-- P2:L3553–3569. -/
theorem GradHistoryCoupling.proof : GradHistoryCoupling.Stmt :=
  GradHistoryCoupling.proof_of GradHistoryBlock.proof

end SigmaModel
