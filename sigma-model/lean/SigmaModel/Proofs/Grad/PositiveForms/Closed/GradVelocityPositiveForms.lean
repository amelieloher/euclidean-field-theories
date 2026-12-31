module

public import SigmaModel.Proofs.Grad.Assembled.Closed.GradLocalTaylor
public import SigmaModel.Proofs.Grad.PositiveForms.Proof
public import SigmaModel.Proofs.Grad.ResponseVelocity.Closed.GradResponseVelocity

/-! `GradVelocityPositiveForms.Stmt`: the inputs of `GradVelocityPositiveForms.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradVelocityPositiveForms.Stmt` without open inputs. -/
theorem GradVelocityPositiveForms.proof : GradVelocityPositiveForms.Stmt :=
  GradVelocityPositiveForms.proof_of
    SigmaModel.GradLocalTaylor.proof
    SigmaModel.GradResponseVelocity.proof

end SigmaModel
