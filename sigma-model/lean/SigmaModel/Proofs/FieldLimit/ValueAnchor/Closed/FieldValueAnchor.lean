module

public import SigmaModel.Proofs.FieldLimit.Scale.Closed.FieldTransfer
public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Proof
public import SigmaModel.Proofs.Mob.Closeness.Closed.MobDirectionCloseness

/-! `FieldValueAnchor.Stmt`: the inputs of `FieldValueAnchor.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldValueAnchor.Stmt` without open inputs. -/
theorem FieldValueAnchor.proof : FieldValueAnchor.Stmt :=
  FieldValueAnchor.proof_of
    SigmaModel.MobDirectionCloseness.proof
    SigmaModel.FieldTransfer.proof

end SigmaModel
