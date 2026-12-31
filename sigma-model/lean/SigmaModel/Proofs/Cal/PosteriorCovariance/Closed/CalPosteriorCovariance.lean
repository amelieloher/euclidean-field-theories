module

public import SigmaModel.Proofs.Cal.PosteriorCovariance.Proof
public import SigmaModel.Proofs.Cal.PosteriorStep.Closed.CalPosteriorStep
public import SigmaModel.Proofs.Cal.Support.Step

/-! `CalPosteriorCovariance.Stmt`: the inputs of `CalPosteriorCovariance.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalPosteriorCovariance.Stmt` without open inputs. -/
theorem CalPosteriorCovariance.proof : CalPosteriorCovariance.Stmt :=
  CalPosteriorCovariance.proof_of
    SigmaModel.CalPosteriorStep.proof
    SigmaModel.CalReverseStepSupport.proof

end SigmaModel
