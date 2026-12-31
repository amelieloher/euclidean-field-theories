module

public import SigmaModel.Proofs.Exp.FarPrediction.Proof
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Obs.Covariance.Prediction

/-! `FarPrediction.Stmt`: the inputs of `FarPrediction.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FarPrediction.Stmt` without open inputs. -/
theorem FarPrediction.proof : FarPrediction.Stmt :=
  FarPrediction.proof_of
    SigmaModel.Prediction.proof
    SigmaModel.LargeStep.proof

end SigmaModel
