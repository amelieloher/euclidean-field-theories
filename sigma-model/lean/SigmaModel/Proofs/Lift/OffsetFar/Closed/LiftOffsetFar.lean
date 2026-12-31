module

public import SigmaModel.Proofs.Lift.OffsetFar.Proof
public import SigmaModel.Proofs.Lift.OneSmooth.Proof

/-! `LiftOffsetFar.Stmt`: the inputs of `LiftOffsetFar.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftOffsetFar.Stmt` without open inputs. -/
theorem LiftOffsetFar.proof : LiftOffsetFar.Stmt :=
  LiftOffsetFar.proof_of
    SigmaModel.LiftOneSmooth.proof

end SigmaModel
