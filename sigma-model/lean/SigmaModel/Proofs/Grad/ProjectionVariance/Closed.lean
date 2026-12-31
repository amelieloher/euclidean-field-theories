module

public import SigmaModel.Proofs.Grad.ProjectionVariance.Proof
public import SigmaModel.Proofs.Grad.HistoryBlock.Main

/-!
# GradProjectionVariance (t.grad.project/variance, P2:L3592–3602)

The statement with its input `GradHistoryBlock` supplied.
-/

public section

namespace SigmaModel

/-- t.grad.project/variance, P2:L3592–3602. -/
theorem GradProjectionVariance.proof : GradProjectionVariance.Stmt :=
  GradProjectionVariance.proof_of GradHistoryBlock.proof

end SigmaModel

end
