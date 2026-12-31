module

public import SigmaModel.Proofs.Cal.Assembled.Closed.CalScalarControlled
public import SigmaModel.Proofs.Cal.Cancel.Closed.CalCancel
public import SigmaModel.Proofs.Cal.Closed.CalBonds
public import SigmaModel.Proofs.Cal.PosteriorAgreement.Closed.CalPosteriorAgreement
public import SigmaModel.Proofs.Cal.PosteriorCovariance.Closed.CalPosteriorCovariance
public import SigmaModel.Proofs.Cal.ScalarBump.Proof
public import SigmaModel.Proofs.Cal.ScalarMoments.Closed.CalScalarMoments

/-! `CalScalarBump.Stmt`: the inputs of `CalScalarBump.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalScalarBump.Stmt` without open inputs. -/
theorem CalScalarBump.proof : CalScalarBump.Stmt :=
  CalScalarBump.proof_of
    SigmaModel.CalScalarControlled.proof
    SigmaModel.CalScalarMoments.proof
    SigmaModel.CalPosteriorAgreement.proof
    SigmaModel.CalPosteriorCovariance.proof
    SigmaModel.CalCancel.proof
    SigmaModel.CalBonds.proof

end SigmaModel
