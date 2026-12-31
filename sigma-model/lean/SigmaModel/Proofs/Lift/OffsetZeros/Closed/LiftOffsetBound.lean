module

public import SigmaModel.Proofs.Lift.OffsetFar.Closed.LiftOffsetFar
public import SigmaModel.Proofs.Lift.OffsetNear.Closed.LiftOffsetNear
public import SigmaModel.Proofs.Lift.OffsetZeros.Bound

/-! `LiftOffsetBound.Stmt`: the inputs of `LiftOffsetBound.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftOffsetBound.Stmt` without open inputs. -/
theorem LiftOffsetBound.proof : LiftOffsetBound.Stmt :=
  LiftOffsetBound.proof_of
    SigmaModel.LiftOffsetNear.proof
    SigmaModel.LiftOffsetFar.proof

end SigmaModel
