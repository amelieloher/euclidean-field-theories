module

public import SigmaModel.Proofs.Point.Heat.Proof
public import SigmaModel.Proofs.Point.HeatCompare.Closed.PointHeatComparisons

/-! `PointHeatGradient.Stmt`: the inputs of `PointHeatGradient.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointHeatGradient.Stmt` without open inputs. -/
theorem PointHeatGradient.proof : PointHeatGradient.Stmt :=
  PointHeatGradient.proof_of
    SigmaModel.PointHeatComparisons.proof

end SigmaModel
