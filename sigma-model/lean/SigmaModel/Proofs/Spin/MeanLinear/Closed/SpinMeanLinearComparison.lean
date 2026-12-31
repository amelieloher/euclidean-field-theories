module

public import SigmaModel.Proofs.Spin.ErrorFields.Closed.SpinErrorFields
public import SigmaModel.Proofs.Spin.MeanLinear.Comparison
public import SigmaModel.Proofs.Spin.Prediction.Closed.SpinPrediction

/-! `SpinMeanLinearComparison.Stmt`: the inputs of `SpinMeanLinearComparison.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SpinMeanLinearComparison.Stmt` without open inputs. -/
theorem SpinMeanLinearComparison.proof : SpinMeanLinearComparison.Stmt :=
  SpinMeanLinearComparison.proof_of
    SigmaModel.SpinPrediction.proof
    SigmaModel.SpinErrorFields.proof

end SigmaModel
