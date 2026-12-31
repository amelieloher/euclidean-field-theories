module

public import SigmaModel.Proofs.Grad.Assembled.GradProjectionGradient
public import SigmaModel.Proofs.Grad.ProjectionDirect.Main
public import SigmaModel.Proofs.Grad.ProjectionOmissions.Closed

/-! `GradProjectionGradient.Stmt`: the inputs of `GradProjectionGradient.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradProjectionGradient.Stmt` without open inputs. -/
theorem GradProjectionGradient.proof : GradProjectionGradient.Stmt :=
  GradProjectionGradient.proof_of
    SigmaModel.GradProjectionDirect.proof
    SigmaModel.GradProjectionOmissions.proof

end SigmaModel
