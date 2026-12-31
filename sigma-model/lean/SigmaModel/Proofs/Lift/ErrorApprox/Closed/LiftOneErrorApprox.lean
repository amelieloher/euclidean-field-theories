module

public import SigmaModel.Proofs.Lift.Edge.Closed.LiftOneEdge
public import SigmaModel.Proofs.Lift.ErrorApprox.Proof
public import SigmaModel.Proofs.Lift.OneSmooth.Proof

/-! `LiftOneErrorApprox.Stmt`: the inputs of `LiftOneErrorApprox.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftOneErrorApprox.Stmt` without open inputs. -/
theorem LiftOneErrorApprox.proof : LiftOneErrorApprox.Stmt :=
  LiftOneErrorApprox.proof_of
    SigmaModel.LiftOneSmooth.proof
    SigmaModel.LiftOneEdge.proof

end SigmaModel
