module

public import SigmaModel.Proofs.Mob.DirectionGram.Closed.MobDirectionGram
public import SigmaModel.Proofs.Mob.MeanCloseness.Closed.MobMeanCloseness
public import SigmaModel.Proofs.Mob.TrialGradient.Proof
public import SigmaModel.Proofs.Mob.WaveScales.Proof

/-! `MobTrialGradient.Stmt`: the inputs of `MobTrialGradient.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobTrialGradient.Stmt` without open inputs. -/
theorem MobTrialGradient.proof : MobTrialGradient.Stmt :=
  MobTrialGradient.proof_of
    SigmaModel.MobDirectionGram.proof
    SigmaModel.MobMeanCloseness.proof
    SigmaModel.MobWaveScales.proof

end SigmaModel
