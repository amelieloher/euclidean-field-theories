module

public import SigmaModel.Proofs.Exp.FarPrediction.Closed.FarPrediction
public import SigmaModel.Proofs.Exp.FarResidual.Bounds
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Obs.Covariance.Prediction

/-! `FarBounds.Stmt`: the inputs of `FarBounds.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FarBounds.Stmt` without open inputs. -/
theorem FarBounds.proof : FarBounds.Stmt :=
  FarBounds.proof_of
    SigmaModel.FarPrediction.proof
    SigmaModel.Prediction.proof
    SigmaModel.LargeStep.proof

end SigmaModel
