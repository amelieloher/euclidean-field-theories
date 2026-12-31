module

public import SigmaModel.Proofs.Point.HeatCells.Closed.PointHeatCellMoments
public import SigmaModel.Proofs.Point.HeatCompare.Comparison
public import SigmaModel.Proofs.Point.Predict.Closed.PointPredict
public import SigmaModel.Proofs.Point.Predict.Closed.PointPredictionMean

/-! `PointHeatComparisons.Stmt`: the inputs of `PointHeatComparisons.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointHeatComparisons.Stmt` without open inputs. -/
theorem PointHeatComparisons.proof : PointHeatComparisons.Stmt :=
  PointHeatComparisons.proof_of
    SigmaModel.PointHeatCellMoments.proof
    SigmaModel.PointPredict.proof
    SigmaModel.PointPredictionMean.proof

end SigmaModel
