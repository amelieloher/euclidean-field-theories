module

public import SigmaModel.Proofs.Excess.Window.Closed.CountWindow
public import SigmaModel.Proofs.Main.Closed.TheoremA
public import SigmaModel.Proofs.Point.Predict.Mean

/-! `PointPredictionMean.Stmt`: the inputs of `PointPredictionMean.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointPredictionMean.Stmt` without open inputs. -/
theorem PointPredictionMean.proof : PointPredictionMean.Stmt :=
  PointPredictionMean.proof_of
    SigmaModel.CountWindow.proof
    SigmaModel.TheoremA.proof

end SigmaModel
