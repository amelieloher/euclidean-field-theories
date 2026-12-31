module

public import SigmaModel.Proofs.Excess.Window.Closed.CountWindow
public import SigmaModel.Proofs.Main.Closed.TheoremA
public import SigmaModel.Proofs.Point.Dyadic.Closed.PointPredictDyadic
public import SigmaModel.Proofs.Point.Predict.Predict

/-! `PointPredict.Stmt`: the inputs of `PointPredict.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointPredict.Stmt` without open inputs. -/
theorem PointPredict.proof : PointPredict.Stmt :=
  PointPredict.proof_of
    SigmaModel.PointPredictDyadic.proof
    SigmaModel.CountWindow.proof
    SigmaModel.TheoremA.proof

end SigmaModel
