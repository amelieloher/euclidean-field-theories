module

public import SigmaModel.Proofs.Mob.Nested.Observed
public import SigmaModel.Proofs.Spin.Means.Closed.SpinMeanCloseness

/-! `MobObservedDirection.Stmt`: the inputs of `MobObservedDirection.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MobObservedDirection.Stmt` without open inputs. -/
theorem MobObservedDirection.proof : MobObservedDirection.Stmt :=
  MobObservedDirection.proof_of
    SigmaModel.SpinMeanCloseness.proof

end SigmaModel
