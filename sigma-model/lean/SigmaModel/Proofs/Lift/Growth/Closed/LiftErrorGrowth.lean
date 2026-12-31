module

public import SigmaModel.Proofs.Lift.Growth.Proof
public import SigmaModel.Proofs.Lift.OneRange.Proof
public import SigmaModel.Proofs.Lift.OneSmooth.Proof

/-! `LiftErrorGrowth.Stmt`: the inputs of `LiftErrorGrowth.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftErrorGrowth.Stmt` without open inputs. -/
theorem LiftErrorGrowth.proof : LiftErrorGrowth.Stmt :=
  LiftErrorGrowth.proof_of
    SigmaModel.LiftOneSmooth.proof
    SigmaModel.LiftOneRange.proof

end SigmaModel
