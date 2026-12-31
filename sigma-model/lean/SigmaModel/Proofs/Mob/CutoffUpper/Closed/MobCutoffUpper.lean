module

public import SigmaModel.Proofs.Mob.CutoffUpper.Proof
public import SigmaModel.Proofs.Mob.Radial.Closed.MobTrialRadial
public import SigmaModel.Proofs.Mob.TrialGradient.Closed.MobTrialGradient
public import SigmaModel.Proofs.Mob.TrialValue.Closed.MobTrialValue
public import SigmaModel.Proofs.Mob.UpperProfile.Closed.MobUpperProfile

/-! `MobCutoffUpper.Stmt`: the inputs of `MobCutoffUpper.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobCutoffUpper.Stmt` without open inputs. -/
theorem MobCutoffUpper.proof : MobCutoffUpper.Stmt :=
  MobCutoffUpper.proof_of
    SigmaModel.MobUpperProfile.proof
    SigmaModel.MobTrialValue.proof
    SigmaModel.MobTrialGradient.proof
    SigmaModel.MobTrialRadial.proof

end SigmaModel
