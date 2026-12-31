module

public import SigmaModel.Proofs.Grad.Assembled.GradLocalTaylor
public import SigmaModel.Proofs.Grad.TaylorJetsLaw.Closed.GradTaylorJetsLaw
public import SigmaModel.Proofs.Grad.TaylorJetsZero.Closed.GradTaylorJetsZero
public import SigmaModel.Proofs.Grad.TaylorMinimum.Closed.GradTaylorMinimum

/-! `GradLocalTaylor.Stmt`: the inputs of `GradLocalTaylor.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradLocalTaylor.Stmt` without open inputs. -/
theorem GradLocalTaylor.proof : GradLocalTaylor.Stmt :=
  GradLocalTaylor.proof_of
    SigmaModel.GradTaylorJetsZero.proof
    SigmaModel.GradTaylorMinimum.proof
    SigmaModel.GradTaylorJetsLaw.proof

end SigmaModel
