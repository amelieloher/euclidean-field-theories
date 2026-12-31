module

public import SigmaModel.Proofs.Lift.Growth.Closed.LiftErrorGrowth
public import SigmaModel.Proofs.Lift.OffsetNear.Proof
public import SigmaModel.Proofs.Lift.OneSmooth.Proof

/-! `LiftOffsetNear.Stmt`: the inputs of `LiftOffsetNear.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftOffsetNear.Stmt` without open inputs. -/
theorem LiftOffsetNear.proof : LiftOffsetNear.Stmt :=
  LiftOffsetNear.proof_of
    SigmaModel.LiftErrorGrowth.proof
    SigmaModel.LiftOneSmooth.proof

end SigmaModel
