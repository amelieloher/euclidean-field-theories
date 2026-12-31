module

public import SigmaModel.Proofs.Lift.Equivariance.Proof
public import SigmaModel.Proofs.Lift.UncutEquivariance.Closed.LiftUncutEquivariance

/-! `LiftOneEquivariance.Stmt`: the inputs of `LiftOneEquivariance.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftOneEquivariance.Stmt` without open inputs. -/
theorem LiftOneEquivariance.proof : LiftOneEquivariance.Stmt :=
  LiftOneEquivariance.proof_of
    SigmaModel.LiftUncutEquivariance.proof

end SigmaModel
