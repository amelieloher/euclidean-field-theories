module

public import SigmaModel.Proofs.Lift.Bands.Closed.LiftBands
public import SigmaModel.Proofs.Lift.SquareSum.Proof

/-! `LiftSquareSum.Stmt`: the inputs of `LiftSquareSum.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftSquareSum.Stmt` without open inputs. -/
theorem LiftSquareSum.proof : LiftSquareSum.Stmt :=
  LiftSquareSum.proof_of
    SigmaModel.LiftBands.proof

end SigmaModel
