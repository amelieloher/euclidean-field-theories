module

public import SigmaModel.Proofs.FieldLimit.Scale.Closed.FieldTransfer
public import SigmaModel.Proofs.FieldLimit.Split.Split

/-! `FieldSplit.Stmt`: the inputs of `FieldSplit.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldSplit.Stmt` without open inputs. -/
theorem FieldSplit.proof : FieldSplit.Stmt :=
  FieldSplit.proof_of
    SigmaModel.FieldTransfer.proof

end SigmaModel
