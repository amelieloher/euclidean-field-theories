module

public import SigmaModel.Proofs.Cost.FactorTwo.Closed.CostTraceRate
public import SigmaModel.Proofs.Mob.Boundary.Proof
public import SigmaModel.Proofs.Mob.WaveScales.Proof

/-! `MobBoundaryCost.Stmt`: the inputs of `MobBoundaryCost.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobBoundaryCost.Stmt` without open inputs. -/
theorem MobBoundaryCost.proof : MobBoundaryCost.Stmt :=
  MobBoundaryCost.proof_of
    SigmaModel.CostTraceRate.proof
    SigmaModel.MobWaveScales.proof

end SigmaModel
