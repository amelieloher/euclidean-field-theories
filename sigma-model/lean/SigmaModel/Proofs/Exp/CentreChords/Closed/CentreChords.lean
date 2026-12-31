module

public import SigmaModel.Proofs.Exp.CentreChords.Proof
public import SigmaModel.Proofs.Exp.FarPrediction.Closed.FarPrediction
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Obs.Covariance.Prediction

/-! `CentreChords.Stmt`: the inputs of `CentreChords.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CentreChords.Stmt` without open inputs. -/
theorem CentreChords.proof : CentreChords.Stmt :=
  CentreChords.proof_of
    SigmaModel.Prediction.proof
    SigmaModel.FarPrediction.proof
    SigmaModel.LargeStep.proof

end SigmaModel
