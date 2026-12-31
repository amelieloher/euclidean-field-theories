module

public import SigmaModel.Proofs.Grad.CoordinateMoments.Closed.GradCoordinateMoments
public import SigmaModel.Proofs.Grad.ResponseMean.Proof
public import SigmaModel.Proofs.Grad.ResponseNorm.Closed.GradResponseNorm
public import SigmaModel.Proofs.Grad.SourceBound.Closed.GradSourceBound
public import SigmaModel.Proofs.Grad.TaylorJetsLaw.Closed.GradTaylorJetsLaw

/-! `GradResponseMean.Stmt`: the inputs of `GradResponseMean.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradResponseMean.Stmt` without open inputs. -/
theorem GradResponseMean.proof : GradResponseMean.Stmt :=
  GradResponseMean.proof_of
    SigmaModel.GradSourceBound.proof
    SigmaModel.GradResponseNorm.proof
    SigmaModel.GradCoordinateMoments.proof
    SigmaModel.GradTaylorJetsLaw.proof

end SigmaModel
