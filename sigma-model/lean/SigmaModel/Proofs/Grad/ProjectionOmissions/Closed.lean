module

public import SigmaModel.Proofs.Grad.ProjectionOmissions.Proof
public import SigmaModel.Proofs.Grad.HistoryBlock.Main

/-!
# GradProjectionOmissions (u.grad.omissions, P2:L3581–3589)

The statement with its input `GradHistoryBlock` supplied.
-/

public section

namespace SigmaModel

/-- u.grad.omissions, P2:L3581–3589. -/
theorem GradProjectionOmissions.proof : GradProjectionOmissions.Stmt :=
  GradProjectionOmissions.proof_of GradHistoryBlock.proof

end SigmaModel
