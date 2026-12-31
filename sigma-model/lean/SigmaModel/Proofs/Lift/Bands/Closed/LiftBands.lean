module

public import SigmaModel.Proofs.Lift.BandCoarse.Closed.LiftBandCoarseMatrices
public import SigmaModel.Proofs.Lift.BandFine.Closed.LiftBandFineMatrices
public import SigmaModel.Proofs.Lift.Bands.Bands

/-! `LiftBands.Stmt`: the inputs of `LiftBands.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftBands.Stmt` without open inputs. -/
theorem LiftBands.proof : LiftBands.Stmt :=
  LiftBands.proof_of
    SigmaModel.LiftBandCoarseMatrices.proof
    SigmaModel.LiftBandFineMatrices.proof

end SigmaModel
