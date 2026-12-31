module

public import SigmaModel.Proofs.Point.Early.Closed.PointEarlyDerivative
public import SigmaModel.Proofs.Point.Early.Early

/-! `PointEarly.Stmt`: the inputs of `PointEarly.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointEarly.Stmt` without open inputs. -/
theorem PointEarly.proof : PointEarly.Stmt :=
  PointEarly.proof_of
    SigmaModel.PointEarlyDerivative.proof

end SigmaModel
