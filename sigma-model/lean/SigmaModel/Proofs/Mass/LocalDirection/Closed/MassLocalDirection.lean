module

public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists
public import SigmaModel.Proofs.Mass.LocalDirection.Proof
public import SigmaModel.Proofs.Mass.MeanChord.Closed.MassLocalMeanChord
public import SigmaModel.Proofs.Mob.Closeness.Closed.MobDirectionCloseness
public import SigmaModel.Proofs.Mob.DirectionGram.Closed.MobDirectionGram

/-! `MassLocalDirection.Stmt`: the inputs of `MassLocalDirection.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MassLocalDirection.Stmt` without open inputs. -/
theorem MassLocalDirection.proof : MassLocalDirection.Stmt :=
  MassLocalDirection.proof_of
    SigmaModel.RegularSetupExists.proof
    SigmaModel.MobDirectionCloseness.proof
    SigmaModel.MobDirectionGram.proof
    SigmaModel.MassLocalMeanChord.proof

end SigmaModel
