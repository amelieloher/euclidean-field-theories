module

public import SigmaModel.Proofs.Lift.Gluing.Proof
public import SigmaModel.Proofs.Lift.OneRange.Proof
public import SigmaModel.Proofs.Lift.Range.Proof

/-! `LiftGluing.Stmt`: the inputs of `LiftGluing.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftGluing.Stmt` without open inputs. -/
theorem LiftGluing.proof : LiftGluing.Stmt :=
  LiftGluing.proof_of
    SigmaModel.LiftUncutRange.proof
    SigmaModel.LiftOneRange.proof

end SigmaModel
