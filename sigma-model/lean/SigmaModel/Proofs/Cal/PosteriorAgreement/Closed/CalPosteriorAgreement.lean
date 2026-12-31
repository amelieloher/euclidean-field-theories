module

public import SigmaModel.Proofs.Cal.PosteriorAgreement.Proof
public import SigmaModel.Proofs.Cal.PosteriorStep.Closed.CalPosteriorStep
public import SigmaModel.Proofs.Cal.Support.Step

/-! `CalPosteriorAgreement.Stmt`: the inputs of `CalPosteriorAgreement.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalPosteriorAgreement.Stmt` without open inputs. -/
theorem CalPosteriorAgreement.proof : CalPosteriorAgreement.Stmt :=
  CalPosteriorAgreement.proof_of
    SigmaModel.CalPosteriorStep.proof
    SigmaModel.CalReverseStepSupport.proof

end SigmaModel
