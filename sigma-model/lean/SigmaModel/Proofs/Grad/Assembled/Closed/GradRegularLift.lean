module

public import SigmaModel.Proofs.Grad.Assembled.GradRegularLift
public import SigmaModel.Proofs.Grad.ResponseFormula.Proof
public import SigmaModel.Proofs.Grad.ResponseMean.Closed.GradResponseMean
public import SigmaModel.Proofs.Grad.ResponseNorm.Closed.GradResponseNorm
public import SigmaModel.Proofs.Grad.ResponseVelocity.Closed.GradResponseVelocity
public import SigmaModel.Proofs.Grad.SourceBound.Existence

/-! `GradRegularLift.Stmt`: the inputs of `GradRegularLift.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradRegularLift.Stmt` without open inputs. -/
theorem GradRegularLift.proof : GradRegularLift.Stmt :=
  GradRegularLift.proof_of
    SigmaModel.GradResponseExists.proof
    SigmaModel.GradResponseNorm.proof
    SigmaModel.GradResponseMean.proof
    SigmaModel.GradResponseVelocity.proof
    SigmaModel.GradResponseFormula.proof

end SigmaModel
