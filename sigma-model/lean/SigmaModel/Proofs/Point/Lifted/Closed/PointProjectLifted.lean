module

public import SigmaModel.Proofs.Point.Lifted.Proof
public import SigmaModel.Proofs.Point.Weak.ProjectContract

/-! `PointProjectLifted.Stmt`: the inputs of `PointProjectLifted.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointProjectLifted.Stmt` without open inputs. -/
theorem PointProjectLifted.proof : PointProjectLifted.Stmt :=
  PointProjectLifted.proof_of
    SigmaModel.PointProjectContract.proof

end SigmaModel
