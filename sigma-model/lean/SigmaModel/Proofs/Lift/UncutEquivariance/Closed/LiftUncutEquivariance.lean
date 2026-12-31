module

public import SigmaModel.Proofs.Lift.UncutEquivariance.Proof
public import SigmaModel.Proofs.Lift.VectorPatch.Frame

/-! `LiftUncutEquivariance.Stmt`: the inputs of `LiftUncutEquivariance.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftUncutEquivariance.Stmt` without open inputs. -/
theorem LiftUncutEquivariance.proof : LiftUncutEquivariance.Stmt :=
  LiftUncutEquivariance.proof_of
    SigmaModel.LiftInverseFrame.proof

end SigmaModel
