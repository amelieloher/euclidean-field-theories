module

public import SigmaModel.Proofs.Bg.Forms.Complexify.Proof
public import SigmaModel.Proofs.Cost.FactorTwo.Closed.CostTraceRate
public import SigmaModel.Proofs.Mob.TrialDifference.Proof
public import SigmaModel.Proofs.Mob.WaveScales.Proof

/-! `MobTrialProjectedDifference.Stmt`: the inputs of `MobTrialProjectedDifference.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobTrialProjectedDifference.Stmt` without open inputs. -/
theorem MobTrialProjectedDifference.proof : MobTrialProjectedDifference.Stmt :=
  MobTrialProjectedDifference.proof_of
    SigmaModel.CostTraceRate.proof
    SigmaModel.MobWaveScales.proof
    SigmaModel.Bg.FormComplexify.proof

end SigmaModel
