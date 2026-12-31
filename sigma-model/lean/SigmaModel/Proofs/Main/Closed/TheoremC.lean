module

public import SigmaModel.Proofs.Cost.FactorTwo.Closed.CostTraceRate
public import SigmaModel.Proofs.Main.TheoremC
public import SigmaModel.Proofs.Mob.WeakPeriod.Closed.MobCostWeakPeriod

/-! `TheoremC.Stmt`: the inputs of `TheoremC.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TheoremC.Stmt` without open inputs. -/
theorem TheoremC.proof : TheoremC.Stmt :=
  TheoremC.proof_of
    SigmaModel.CostTraceRate.proof
    SigmaModel.MobCostWeakPeriod.proof

end SigmaModel
