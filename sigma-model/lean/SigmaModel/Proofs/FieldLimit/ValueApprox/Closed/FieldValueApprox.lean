module

public import SigmaModel.Proofs.FieldLimit.Scale.Closed.FieldTransfer
public import SigmaModel.Proofs.FieldLimit.Split.Closed.FieldSplit
public import SigmaModel.Proofs.FieldLimit.ValueApprox.Proof
public import SigmaModel.Proofs.Mob.Closeness.Closed.MobDirectionCloseness

/-! `FieldValueApprox.Stmt`: the inputs of `FieldValueApprox.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldValueApprox.Stmt` without open inputs. -/
theorem FieldValueApprox.proof : FieldValueApprox.Stmt :=
  FieldValueApprox.proof_of
    SigmaModel.FieldSplit.proof
    SigmaModel.MobDirectionCloseness.proof
    SigmaModel.FieldTransfer.proof

end SigmaModel
