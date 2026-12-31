module

public import SigmaModel.Proofs.Point.Dyadic.Prediction
public import SigmaModel.Proofs.Point.Return.Closed.PointReturn

/-! `PointPredictDyadic.Stmt`: the inputs of `PointPredictDyadic.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointPredictDyadic.Stmt` without open inputs. -/
theorem PointPredictDyadic.proof : PointPredictDyadic.Stmt :=
  PointPredictDyadic.proof_of
    SigmaModel.PointReturn.proof

end SigmaModel
