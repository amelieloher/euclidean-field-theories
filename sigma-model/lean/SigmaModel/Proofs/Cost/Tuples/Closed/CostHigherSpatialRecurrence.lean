module

public import SigmaModel.Proofs.Cost.Tuples.Recurrence
public import SigmaModel.Proofs.FormCalc.Cost.Box
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import SigmaModel.Proofs.FormCalc.Subdivision.CostSub
public import SigmaModel.Proofs.Loc.Tiles.TileMoment

/-! `CostHigherSpatialRecurrence.Stmt`: the inputs of `CostHigherSpatialRecurrence.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostHigherSpatialRecurrence.Stmt` without open inputs. -/
theorem CostHigherSpatialRecurrence.proof : CostHigherSpatialRecurrence.Stmt :=
  CostHigherSpatialRecurrence.proof_of
    SigmaModel.FormCalc.BoxCost.proof
    SigmaModel.FormCalc.CostSub.proof
    SigmaModel.FormCalc.TraceRatioBounds.proof
    SigmaModel.LocTileMoment.proof

end SigmaModel
