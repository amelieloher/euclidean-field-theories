module

public import SigmaModel.Proofs.Point.Heat.Proof
public import SigmaModel.Proofs.Point.HeatCompare.Closed.PointHeatComparisons

/-! `PointHeat.Stmt`: the inputs of `PointHeat.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointHeat.Stmt` without open inputs. -/
theorem PointHeat.proof : PointHeat.Stmt :=
  PointHeat.proof_of
    SigmaModel.PointHeatComparisons.proof

end SigmaModel
