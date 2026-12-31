module

public import SigmaModel.Proofs.Cost.FactorTwo.Closed.CostTraceRate
public import SigmaModel.Proofs.Mob.Closeness.Closed.MobDirectionCloseness
public import SigmaModel.Proofs.Mob.DirectionGram.Closed.MobDirectionGram
public import SigmaModel.Proofs.Mob.WaveScore.Proof

/-! `MobWaveScore.Stmt`: the inputs of `MobWaveScore.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobWaveScore.Stmt` without open inputs. -/
theorem MobWaveScore.proof : MobWaveScore.Stmt :=
  MobWaveScore.proof_of
    SigmaModel.CostTraceRate.proof
    SigmaModel.MobDirectionCloseness.proof
    SigmaModel.MobDirectionGram.proof

end SigmaModel
