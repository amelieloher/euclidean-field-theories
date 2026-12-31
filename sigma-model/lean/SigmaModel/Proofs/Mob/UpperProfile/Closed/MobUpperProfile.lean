module

public import SigmaModel.Proofs.Mob.UpperProfile.Proof
public import SigmaModel.Proofs.Mob.WaveScales.Proof
public import SigmaModel.Proofs.Spin.Variance.Closed.SpinVariance

/-! `MobUpperProfile.Stmt`: the inputs of `MobUpperProfile.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobUpperProfile.Stmt` without open inputs. -/
theorem MobUpperProfile.proof : MobUpperProfile.Stmt :=
  MobUpperProfile.proof_of
    SigmaModel.MobWaveScales.proof
    SigmaModel.SpinVariance.proof

end SigmaModel
