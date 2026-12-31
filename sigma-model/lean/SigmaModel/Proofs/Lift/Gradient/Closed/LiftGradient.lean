module

public import SigmaModel.Proofs.Lift.Edge.Closed.LiftOneEdge
public import SigmaModel.Proofs.Lift.Gradient.Proof

/-! `LiftGradient.Stmt`: the inputs of `LiftGradient.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftGradient.Stmt` without open inputs. -/
theorem LiftGradient.proof : LiftGradient.Stmt :=
  LiftGradient.proof_of
    SigmaModel.LiftOneEdge.proof

end SigmaModel
