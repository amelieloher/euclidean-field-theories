module

public import SigmaModel.Proofs.Point.EarlyWeight.Proof
public import SigmaModel.Proofs.Point.Heat.Closed.PointHeatGradient

/-! `PointEarlyWeight.Stmt`: the inputs of `PointEarlyWeight.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointEarlyWeight.Stmt` without open inputs. -/
theorem PointEarlyWeight.proof : PointEarlyWeight.Stmt :=
  PointEarlyWeight.proof_of
    SigmaModel.PointHeatGradient.proof

end SigmaModel
