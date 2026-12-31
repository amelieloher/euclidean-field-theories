module

public import SigmaModel.Proofs.Excess.Window.Closed.CountWindow
public import SigmaModel.Proofs.Mob.Closeness.Closed.MobDirectionCloseness
public import SigmaModel.Proofs.Point.HeatCells.Proof

/-! `PointHeatCellMoments.Stmt`: the inputs of `PointHeatCellMoments.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointHeatCellMoments.Stmt` without open inputs. -/
theorem PointHeatCellMoments.proof : PointHeatCellMoments.Stmt :=
  PointHeatCellMoments.proof_of
    SigmaModel.MobDirectionCloseness.proof
    SigmaModel.CountWindow.proof

end SigmaModel
