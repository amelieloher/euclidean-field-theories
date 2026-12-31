module

public import SigmaModel.Proofs.Cost.Higher.HigherMoment
public import SigmaModel.Proofs.Cost.Tuples.Closed.CostHigherSpatialRecurrence
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import SigmaModel.Proofs.Loc.TileScale.Closed.LocTileScale

/-! `CostHigherMoment.Stmt`: the inputs of `CostHigherMoment.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostHigherMoment.Stmt` without open inputs. -/
theorem CostHigherMoment.proof : CostHigherMoment.Stmt :=
  CostHigherMoment.proof_of
    SigmaModel.CostHigherSpatialRecurrence.proof
    SigmaModel.LocTileScale.proof
    SigmaModel.FormCalc.TraceRatioBounds.proof

end SigmaModel
