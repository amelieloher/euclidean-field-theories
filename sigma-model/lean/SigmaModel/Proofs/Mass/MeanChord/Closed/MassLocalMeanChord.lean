module

public import SigmaModel.Proofs.Cost.AngleChord.Closed.CostAngleChord
public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists
public import SigmaModel.Proofs.Mass.MeanChord.Proof
public import SigmaModel.Proofs.Spin.Means.Closed.SpinMeanCloseness

/-! `MassLocalMeanChord.Stmt`: the inputs of `MassLocalMeanChord.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MassLocalMeanChord.Stmt` without open inputs. -/
theorem MassLocalMeanChord.proof : MassLocalMeanChord.Stmt :=
  MassLocalMeanChord.proof_of
    SigmaModel.RegularSetupExists.proof
    SigmaModel.SpinMeanCloseness.proof
    SigmaModel.CostAngleChord.proof

end SigmaModel
