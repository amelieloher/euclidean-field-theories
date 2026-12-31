module

public import SigmaModel.Proofs.Cal.Cancel.Closed.CalCancel
public import SigmaModel.Proofs.Cal.Closed.CalBonds
public import SigmaModel.Proofs.Cal.PosteriorAgreement.Closed.CalPosteriorAgreement
public import SigmaModel.Proofs.Cal.PosteriorCovariance.Closed.CalPosteriorCovariance
public import SigmaModel.Proofs.Cal.ScalarLong.Proof
public import SigmaModel.Proofs.Cal.Support.Step
public import SigmaModel.Proofs.Cal.WeightedAverage.Average

/-! `CalScalarLong.Stmt`: the inputs of `CalScalarLong.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalScalarLong.Stmt` without open inputs. -/
theorem CalScalarLong.proof : CalScalarLong.Stmt :=
  CalScalarLong.proof_of
    SigmaModel.CalCancel.proof
    SigmaModel.CalBonds.proof
    SigmaModel.CalReverseStepSupport.proof
    SigmaModel.CalWeightedAverage.proof
    SigmaModel.CalPosteriorAgreement.proof
    SigmaModel.CalPosteriorCovariance.proof

end SigmaModel
