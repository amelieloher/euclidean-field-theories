module

public import SigmaModel.Proofs.Lift.BandCoarse.Proof
public import SigmaModel.Proofs.Obs.Trace.Rows

/-! `LiftBandCoarseMatrices.Stmt`: the inputs of `LiftBandCoarseMatrices.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftBandCoarseMatrices.Stmt` without open inputs. -/
theorem LiftBandCoarseMatrices.proof : LiftBandCoarseMatrices.Stmt :=
  LiftBandCoarseMatrices.proof_of
    SigmaModel.TraceRows.proof

end SigmaModel
