module

public import SigmaModel.Proofs.Point.FreeHeat.HeatApprox
public import SigmaModel.Proofs.Point.Limit.Correlation

/-! `PointCorrelationLimit.Stmt`: the inputs of `PointCorrelationLimit.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointCorrelationLimit.Stmt` without open inputs. -/
theorem PointCorrelationLimit.proof : PointCorrelationLimit.Stmt :=
  PointCorrelationLimit.proof_of
    SigmaModel.PointFreeHeatApprox.proof

end SigmaModel
