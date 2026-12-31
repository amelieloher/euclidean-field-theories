module

public import SigmaModel.Proofs.Lift.GradRows.Proof
public import SigmaModel.Proofs.Lift.RowCancellation.Proof
public import SigmaModel.Proofs.Obs.Covariance.Prediction

/-! `LiftGradRows.Stmt`: the inputs of `LiftGradRows.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftGradRows.Stmt` without open inputs. -/
theorem LiftGradRows.proof : LiftGradRows.Stmt :=
  LiftGradRows.proof_of
    SigmaModel.Prediction.proof
    SigmaModel.LiftRowCancellation.proof

end SigmaModel
