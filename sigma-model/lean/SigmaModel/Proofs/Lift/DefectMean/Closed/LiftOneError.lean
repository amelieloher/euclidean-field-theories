module

public import SigmaModel.Proofs.Lift.DefectMean.OneError
public import SigmaModel.Proofs.Lift.ErrorApprox.Closed.LiftOneErrorApprox
public import SigmaModel.Proofs.Lift.OneSmooth.Proof

/-! `LiftOneError.Stmt`: the inputs of `LiftOneError.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftOneError.Stmt` without open inputs. -/
theorem LiftOneError.proof : LiftOneError.Stmt :=
  LiftOneError.proof_of
    SigmaModel.LiftOneErrorApprox.proof
    SigmaModel.LiftOneSmooth.proof

end SigmaModel
