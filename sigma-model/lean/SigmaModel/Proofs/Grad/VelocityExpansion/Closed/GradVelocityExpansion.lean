module

public import SigmaModel.Proofs.Grad.Assembled.Closed.GradLocalTaylor
public import SigmaModel.Proofs.Grad.SourceBound.Closed.GradSourceBound
public import SigmaModel.Proofs.Grad.VelocityExpansion.Proof

/-! `GradVelocityExpansion.Stmt`: the inputs of `GradVelocityExpansion.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradVelocityExpansion.Stmt` without open inputs. -/
theorem GradVelocityExpansion.proof : GradVelocityExpansion.Stmt :=
  GradVelocityExpansion.proof_of
    SigmaModel.GradLocalTaylor.proof
    SigmaModel.GradSourceBound.proof

end SigmaModel
