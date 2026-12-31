module

public import SigmaModel.Proofs.Grad.ResponseNorm.Closed.GradResponseNorm
public import SigmaModel.Proofs.Grad.ResponseVelocity.Proof

/-! `GradResponseVelocity.Stmt`: the inputs of `GradResponseVelocity.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradResponseVelocity.Stmt` without open inputs. -/
theorem GradResponseVelocity.proof : GradResponseVelocity.Stmt :=
  GradResponseVelocity.proof_of
    SigmaModel.GradResponseNorm.proof

end SigmaModel
