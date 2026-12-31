module

public import SigmaModel.Proofs.FieldLimit.Increments.Increments
public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Closed.FieldShortRefinement

/-! `FieldIncrements.Stmt`: the inputs of `FieldIncrements.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FieldIncrements.Stmt` without open inputs. -/
theorem FieldIncrements.proof : FieldIncrements.Stmt :=
  FieldIncrements.proof_of
    SigmaModel.FieldShortRefinement.proof

end SigmaModel
