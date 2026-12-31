module

public import SigmaModel.Proofs.Spin.ErrorFields.Closed.SpinErrorFields
public import SigmaModel.Proofs.Spin.MeanLinear.Means
public import SigmaModel.Proofs.Spin.Means.Closed.SpinMeanAxisMoments
public import SigmaModel.Proofs.Spin.Prediction.Closed.SpinPrediction

/-! `SpinMeans.Stmt`: the inputs of `SpinMeans.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SpinMeans.Stmt` without open inputs. -/
theorem SpinMeans.proof : SpinMeans.Stmt :=
  SpinMeans.proof_of
    SigmaModel.SpinMeanAxisMoments.proof
    SigmaModel.SpinPrediction.proof
    SigmaModel.SpinErrorFields.proof

end SigmaModel
