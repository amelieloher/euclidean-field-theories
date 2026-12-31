module

public import SigmaModel.Proofs.Point.Copy.Copy
public import SigmaModel.Proofs.Point.Weak.ProjectContract
public import SigmaModel.Proofs.Point.Weighted.Closed.PointProjectWeighted

/-! `PointProjectCopy.Stmt`: the inputs of `PointProjectCopy.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointProjectCopy.Stmt` without open inputs. -/
theorem PointProjectCopy.proof : PointProjectCopy.Stmt :=
  PointProjectCopy.proof_of
    SigmaModel.PointProjectWeighted.proof
    SigmaModel.PointProjectContract.proof

end SigmaModel
