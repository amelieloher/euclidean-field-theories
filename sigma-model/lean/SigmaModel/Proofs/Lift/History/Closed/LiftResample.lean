module

public import SigmaModel.Proofs.Lift.History.Resample
public import SigmaModel.Proofs.Lift.ResampleCoupled.Closed.LiftResampleCoupled

/-! `LiftResample.Stmt`: the inputs of `LiftResample.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftResample.Stmt` without open inputs. -/
theorem LiftResample.proof : LiftResample.Stmt :=
  LiftResample.proof_of
    SigmaModel.LiftResampleCoupled.proof

end SigmaModel
