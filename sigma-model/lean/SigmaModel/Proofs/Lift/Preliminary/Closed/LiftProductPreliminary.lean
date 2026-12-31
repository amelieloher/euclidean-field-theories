module

public import SigmaModel.Proofs.Lift.Edge.Closed.LiftOneEdge
public import SigmaModel.Proofs.Lift.OneSmooth.Proof
public import SigmaModel.Proofs.Lift.Preliminary.Proof

/-! `LiftProductPreliminary.Stmt`: the inputs of `LiftProductPreliminary.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftProductPreliminary.Stmt` without open inputs. -/
theorem LiftProductPreliminary.proof : LiftProductPreliminary.Stmt :=
  LiftProductPreliminary.proof_of
    SigmaModel.LiftOneEdge.proof
    SigmaModel.LiftOneSmooth.proof

end SigmaModel
