module

public import SigmaModel.Proofs.FieldLimit.Observed.Proof
public import SigmaModel.Proofs.Mob.Closeness.Closed.MobDirectionCloseness

/-! `FieldObservedAverage.Stmt`: the inputs of `FieldObservedAverage.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldObservedAverage.Stmt` without open inputs. -/
theorem FieldObservedAverage.proof : FieldObservedAverage.Stmt :=
  FieldObservedAverage.proof_of
    SigmaModel.MobDirectionCloseness.proof

end SigmaModel
