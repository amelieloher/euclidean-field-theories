module

public import SigmaModel.Proofs.FieldLimit.Scale.Closed.FieldTransfer
public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Closed.FieldValueAnchor
public import SigmaModel.Proofs.FieldLimit.ValueGamma.Proof
public import SigmaModel.Proofs.Mob.Closeness.Closed.MobDirectionCloseness
public import SigmaModel.Proofs.Mob.DirectionGram.Closed.MobDirectionGram

/-! `FieldValueGamma.Stmt`: the inputs of `FieldValueGamma.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldValueGamma.Stmt` without open inputs. -/
theorem FieldValueGamma.proof : FieldValueGamma.Stmt :=
  FieldValueGamma.proof_of
    SigmaModel.MobDirectionGram.proof
    SigmaModel.MobDirectionCloseness.proof
    SigmaModel.FieldTransfer.proof
    SigmaModel.FieldValueAnchor.proof

end SigmaModel
