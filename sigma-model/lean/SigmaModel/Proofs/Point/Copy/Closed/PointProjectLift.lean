module

public import SigmaModel.Proofs.Point.Copy.Lift
public import SigmaModel.Proofs.Point.Weak.ProjectContract

/-! `PointProjectLift.Stmt`: the inputs of `PointProjectLift.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointProjectLift.Stmt` without open inputs. -/
theorem PointProjectLift.proof : PointProjectLift.Stmt :=
  PointProjectLift.proof_of
    SigmaModel.PointProjectContract.proof

end SigmaModel
