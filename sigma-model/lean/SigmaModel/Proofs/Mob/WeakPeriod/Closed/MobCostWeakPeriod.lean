module

public import SigmaModel.Proofs.Cost.FactorTwo.Closed.CostTraceRate
public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists
public import SigmaModel.Proofs.Mob.Closeness.Closed.MobDirectionCloseness
public import SigmaModel.Proofs.Mob.DirectionGram.Closed.MobDirectionGram
public import SigmaModel.Proofs.Mob.MeanCloseness.Closed.MobMeanCloseness
public import SigmaModel.Proofs.Mob.WeakPeriod.Proof

/-! `MobCostWeakPeriod.Stmt`: the inputs of `MobCostWeakPeriod.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobCostWeakPeriod.Stmt` without open inputs. -/
theorem MobCostWeakPeriod.proof : MobCostWeakPeriod.Stmt :=
  MobCostWeakPeriod.proof_of
    SigmaModel.RegularSetupExists.proof
    SigmaModel.CostTraceRate.proof
    SigmaModel.MobMeanCloseness.proof
    SigmaModel.MobDirectionCloseness.proof
    SigmaModel.MobDirectionGram.proof

end SigmaModel
