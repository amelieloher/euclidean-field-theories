module

public import SigmaModel.Proofs.Point.Axial.RelativePlane
public import SigmaModel.Proofs.Point.Limit.Closed.PointCorrelationLimit

/-! `PointRelativePlane.Stmt`: the inputs of `PointRelativePlane.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointRelativePlane.Stmt` without open inputs. -/
theorem PointRelativePlane.proof : PointRelativePlane.Stmt :=
  PointRelativePlane.proof_of
    SigmaModel.PointCorrelationLimit.proof

end SigmaModel
