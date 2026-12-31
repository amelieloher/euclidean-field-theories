module

public import SigmaModel.Proofs.Mob.MeanCloseness.Proof
public import SigmaModel.Proofs.Spin.Means.Closed.SpinMeanCloseness

/-! `MobMeanCloseness.Stmt`: the inputs of `MobMeanCloseness.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobMeanCloseness.Stmt` without open inputs. -/
theorem MobMeanCloseness.proof : MobMeanCloseness.Stmt :=
  MobMeanCloseness.proof_of
    SigmaModel.SpinMeanCloseness.proof

end SigmaModel
