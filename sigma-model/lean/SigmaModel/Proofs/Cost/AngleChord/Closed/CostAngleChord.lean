module

public import SigmaModel.Proofs.Cost.AngleChord.Proof
public import SigmaModel.Proofs.Spin.Prediction.Closed.SpinPrediction

/-! `CostAngleChord.Stmt`: the inputs of `CostAngleChord.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostAngleChord.Stmt` without open inputs. -/
theorem CostAngleChord.proof : CostAngleChord.Stmt :=
  CostAngleChord.proof_of
    SigmaModel.SpinPrediction.proof

end SigmaModel
