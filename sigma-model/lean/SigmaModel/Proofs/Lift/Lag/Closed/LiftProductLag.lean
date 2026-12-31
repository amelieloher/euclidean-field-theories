module

public import SigmaModel.Proofs.Lift.Edge.Closed.LiftOneEdge
public import SigmaModel.Proofs.Lift.Lag.Proof
public import SigmaModel.Proofs.Lift.OneSmooth.Proof
public import SigmaModel.Proofs.Lift.Preliminary.Closed.LiftProductPreliminary

/-! `LiftProductLag.Stmt`: the inputs of `LiftProductLag.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftProductLag.Stmt` without open inputs. -/
theorem LiftProductLag.proof : LiftProductLag.Stmt :=
  LiftProductLag.proof_of
    SigmaModel.LiftProductPreliminary.proof
    SigmaModel.LiftOneEdge.proof
    SigmaModel.LiftOneSmooth.proof

end SigmaModel
