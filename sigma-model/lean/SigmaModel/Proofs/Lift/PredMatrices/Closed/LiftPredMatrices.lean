module

public import SigmaModel.Proofs.Lift.GradRows.Closed.LiftGradRows
public import SigmaModel.Proofs.Lift.PredMatrices.Proof

/-! `LiftPredMatrices.Stmt`: the inputs of `LiftPredMatrices.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftPredMatrices.Stmt` without open inputs. -/
theorem LiftPredMatrices.proof : LiftPredMatrices.Stmt :=
  LiftPredMatrices.proof_of
    SigmaModel.LiftGradRows.proof

end SigmaModel
