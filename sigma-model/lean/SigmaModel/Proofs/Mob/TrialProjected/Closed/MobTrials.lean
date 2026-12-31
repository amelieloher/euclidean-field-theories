module

public import SigmaModel.Proofs.Cost.Copied.Closed.CostCopiedBound
public import SigmaModel.Proofs.Mob.RadialReduction.Proof
public import SigmaModel.Proofs.Mob.TrialProjected.FromInputs

/-! `MobTrials.Stmt`: the inputs of `MobTrials.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobTrials.Stmt` without open inputs. -/
theorem MobTrials.proof : MobTrials.Stmt :=
  MobTrials.proof_of
    SigmaModel.MobRadialReduction.proof
    SigmaModel.CostCopiedBound.proof

end SigmaModel
