module

public import SigmaModel.Proofs.FieldLimit.IncrementValues.Proof
public import SigmaModel.Proofs.FieldLimit.Increments.Closed.FieldIncrements
public import SigmaModel.Proofs.FieldLimit.Split.Closed.FieldSplit

/-! `FieldIncrementValues.Stmt`: the inputs of `FieldIncrementValues.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldIncrementValues.Stmt` without open inputs. -/
theorem FieldIncrementValues.proof : FieldIncrementValues.Stmt :=
  FieldIncrementValues.proof_of
    SigmaModel.FieldSplit.proof
    SigmaModel.FieldIncrements.proof

end SigmaModel
