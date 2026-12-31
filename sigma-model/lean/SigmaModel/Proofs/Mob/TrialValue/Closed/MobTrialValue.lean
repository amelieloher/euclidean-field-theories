module

public import SigmaModel.Proofs.Mob.Closeness.Closed.MobDirectionCloseness
public import SigmaModel.Proofs.Mob.TrialValue.Proof
public import SigmaModel.Proofs.Mob.WaveScales.Proof

/-! `MobTrialValue.Stmt`: the inputs of `MobTrialValue.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobTrialValue.Stmt` without open inputs. -/
theorem MobTrialValue.proof : MobTrialValue.Stmt :=
  MobTrialValue.proof_of
    SigmaModel.MobWaveScales.proof
    SigmaModel.MobDirectionCloseness.proof

end SigmaModel
