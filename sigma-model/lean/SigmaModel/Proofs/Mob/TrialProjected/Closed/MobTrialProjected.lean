module

public import SigmaModel.Proofs.Cost.Copied.Closed.CostCopiedBound
public import SigmaModel.Proofs.Mob.RadialReduction.Proof
public import SigmaModel.Proofs.Mob.TrialProjected.FromInputs

/-! `MobTrialProjected.Stmt`: the inputs of `MobTrialProjected.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobTrialProjected.Stmt` without open inputs. -/
theorem MobTrialProjected.proof : MobTrialProjected.Stmt :=
  MobTrialProjected.proof_of
    SigmaModel.MobRadialReduction.proof
    SigmaModel.CostCopiedBound.proof

end SigmaModel
