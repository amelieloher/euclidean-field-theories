module

public import SigmaModel.Proofs.Mob.ConditionalLower.Main
public import SigmaModel.Proofs.Mob.Radial.Closed.MobTrialRadial
public import SigmaModel.Proofs.Mob.TrialProjected.Closed.MobTrials
public import SigmaModel.Proofs.Mob.WaveScales.Proof
public import SigmaModel.Proofs.Mob.WaveScore.Closed.MobWaveScore

/-! `MobConditionalLower.Stmt`: the inputs of `MobConditionalLower.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobConditionalLower.Stmt` without open inputs. -/
theorem MobConditionalLower.proof : MobConditionalLower.Stmt :=
  MobConditionalLower.proof_of
    SigmaModel.MobWaveScore.proof
    SigmaModel.MobTrials.proof
    SigmaModel.MobTrialRadial.proof
    SigmaModel.MobWaveScales.proof

end SigmaModel
