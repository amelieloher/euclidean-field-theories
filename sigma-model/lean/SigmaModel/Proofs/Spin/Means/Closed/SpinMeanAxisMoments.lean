module

public import SigmaModel.Proofs.Obs.Isometry.Isometry
public import SigmaModel.Proofs.Spin.ErrorFields.Closed.SpinErrorFields
public import SigmaModel.Proofs.Spin.Grouped.Proof
public import SigmaModel.Proofs.Spin.Grouped.Scales
public import SigmaModel.Proofs.Spin.Means.AxisMoments
public import SigmaModel.Proofs.Spin.Prediction.Closed.SpinPrediction

/-! `SpinMeanAxisMoments.Stmt`: the inputs of `SpinMeanAxisMoments.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SpinMeanAxisMoments.Stmt` without open inputs. -/
theorem SpinMeanAxisMoments.proof : SpinMeanAxisMoments.Stmt :=
  SpinMeanAxisMoments.proof_of
    SigmaModel.Isometry.proof
    SigmaModel.SpinPrediction.proof
    SigmaModel.SpinErrorFields.proof
    SigmaModel.SpinGroupedErrors.proof
    SigmaModel.SpinErrorSum.proof

end SigmaModel
