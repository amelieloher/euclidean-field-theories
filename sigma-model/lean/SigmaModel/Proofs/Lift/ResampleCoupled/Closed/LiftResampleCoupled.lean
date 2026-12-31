module

public import SigmaModel.Proofs.Lift.ResampleCoupled.ResampleCoupled
public import SigmaModel.Proofs.Lift.ResampleInitial.Proof

/-! `LiftResampleCoupled.Stmt`: the inputs of `LiftResampleCoupled.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftResampleCoupled.Stmt` without open inputs. -/
theorem LiftResampleCoupled.proof : LiftResampleCoupled.Stmt :=
  LiftResampleCoupled.proof_of
    SigmaModel.LiftResampleInitial.proof

end SigmaModel
