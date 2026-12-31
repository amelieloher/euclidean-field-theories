module

public import SigmaModel.Proofs.Cost.AngleChord.Closed.CostAngleChord
public import SigmaModel.Proofs.Cost.AngleTensor.Proof
public import SigmaModel.Proofs.Spin.ErrorFields.Closed.SpinErrorFields
public import SigmaModel.Proofs.Spin.Grouped.Proof
public import SigmaModel.Proofs.Spin.Prediction.Closed.SpinPrediction

/-! `CostAngleTensor.Stmt`: the inputs of `CostAngleTensor.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostAngleTensor.Stmt` without open inputs. -/
theorem CostAngleTensor.proof : CostAngleTensor.Stmt :=
  CostAngleTensor.proof_of
    SigmaModel.SpinPrediction.proof
    SigmaModel.SpinErrorFields.proof
    SigmaModel.SpinGroupedErrors.proof
    SigmaModel.CostAngleChord.proof

end SigmaModel
