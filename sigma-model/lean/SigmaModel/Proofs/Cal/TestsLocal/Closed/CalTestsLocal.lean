module

public import SigmaModel.Proofs.Cal.PosteriorAgreement.Closed.CalPosteriorAgreement
public import SigmaModel.Proofs.Cal.ScalarMoments.Closed.CalScalarMoments
public import SigmaModel.Proofs.Cal.TestsLocal.Local

/-! `CalTestsLocal.Stmt`: the inputs of `CalTestsLocal.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalTestsLocal.Stmt` without open inputs. -/
theorem CalTestsLocal.proof : CalTestsLocal.Stmt :=
  CalTestsLocal.proof_of
    SigmaModel.CalScalarMoments.proof
    SigmaModel.CalPosteriorAgreement.proof

end SigmaModel
