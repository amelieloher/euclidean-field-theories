module

public import SigmaModel.Proofs.Lift.BandFine.Proof
public import SigmaModel.Proofs.Lift.GradRows.Closed.LiftGradRows
public import SigmaModel.Proofs.Lift.RowCancellation.Proof

/-! `LiftBandFineMatrices.Stmt`: the inputs of `LiftBandFineMatrices.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftBandFineMatrices.Stmt` without open inputs. -/
theorem LiftBandFineMatrices.proof : LiftBandFineMatrices.Stmt :=
  LiftBandFineMatrices.proof_of
    SigmaModel.LiftRowCancellation.proof
    SigmaModel.LiftGradRows.proof

end SigmaModel
