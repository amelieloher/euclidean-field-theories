module

public import SigmaModel.Proofs.Lift.Edge.Proof
public import SigmaModel.Proofs.Lift.Velocity.Closed.LiftVelocityExpansion

/-! `LiftOneEdge.Stmt`: the inputs of `LiftOneEdge.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftOneEdge.Stmt` without open inputs. -/
theorem LiftOneEdge.proof : LiftOneEdge.Stmt :=
  LiftOneEdge.proof_of
    SigmaModel.LiftVelocityExpansion.proof

end SigmaModel
