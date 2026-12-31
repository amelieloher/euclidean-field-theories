module

public import SigmaModel.Proofs.Point.Early.Derivative
public import SigmaModel.Proofs.Point.EarlyWeight.Closed.PointEarlyWeight

/-! `PointEarlyDerivative.Stmt`: the inputs of `PointEarlyDerivative.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointEarlyDerivative.Stmt` without open inputs. -/
theorem PointEarlyDerivative.proof : PointEarlyDerivative.Stmt :=
  PointEarlyDerivative.proof_of
    SigmaModel.PointEarlyWeight.proof

end SigmaModel
