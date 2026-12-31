module

public import SigmaModel.Proofs.Grad.QuarticJets.Proof
public import SigmaModel.Proofs.Grad.TaylorJetsLaw.Proof
public import SigmaModel.Proofs.Grad.TaylorJetsZero.Closed.GradTaylorJetsZero
public import SigmaModel.Proofs.Grad.TaylorMinimum.Closed.GradTaylorMinimum

/-! `GradTaylorJetsLaw.Stmt`: the inputs of `GradTaylorJetsLaw.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradTaylorJetsLaw.Stmt` without open inputs. -/
theorem GradTaylorJetsLaw.proof : GradTaylorJetsLaw.Stmt :=
  GradTaylorJetsLaw.proof_of
    SigmaModel.GradQuarticJets.proof
    SigmaModel.GradTaylorJetsZero.proof
    SigmaModel.GradTaylorMinimum.proof

end SigmaModel
