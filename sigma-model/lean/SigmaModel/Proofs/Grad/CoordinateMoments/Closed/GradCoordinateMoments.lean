module

public import SigmaModel.Proofs.Grad.Assembled.Closed.GradLocalTaylor
public import SigmaModel.Proofs.Grad.CoordinateMoments.Proof

/-! `GradCoordinateMoments.Stmt`: the inputs of `GradCoordinateMoments.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradCoordinateMoments.Stmt` without open inputs. -/
theorem GradCoordinateMoments.proof : GradCoordinateMoments.Stmt :=
  GradCoordinateMoments.proof_of
    SigmaModel.GradLocalTaylor.proof

end SigmaModel
