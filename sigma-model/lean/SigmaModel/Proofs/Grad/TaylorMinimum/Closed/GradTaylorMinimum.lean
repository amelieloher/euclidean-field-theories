module

public import SigmaModel.Proofs.Grad.QuarticJets.Proof
public import SigmaModel.Proofs.Grad.TaylorMinimum.Proof

/-! `GradTaylorMinimum.Stmt`: the inputs of `GradTaylorMinimum.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradTaylorMinimum.Stmt` without open inputs. -/
theorem GradTaylorMinimum.proof : GradTaylorMinimum.Stmt :=
  GradTaylorMinimum.proof_of
    SigmaModel.GradQuarticJets.proof

end SigmaModel
