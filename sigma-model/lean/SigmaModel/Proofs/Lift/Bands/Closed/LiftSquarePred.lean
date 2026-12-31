module

public import SigmaModel.Proofs.Lift.Bands.SquarePred
public import SigmaModel.Proofs.Lift.PredMatrices.Closed.LiftPredMatrices

/-! `LiftSquarePred.Stmt`: the inputs of `LiftSquarePred.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftSquarePred.Stmt` without open inputs. -/
theorem LiftSquarePred.proof : LiftSquarePred.Stmt :=
  LiftSquarePred.proof_of
    SigmaModel.LiftPredMatrices.proof

end SigmaModel
