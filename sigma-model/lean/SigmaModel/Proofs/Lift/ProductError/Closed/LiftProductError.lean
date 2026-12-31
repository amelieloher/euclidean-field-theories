module

public import SigmaModel.Proofs.Lift.DefectMean.Closed.LiftOneError
public import SigmaModel.Proofs.Lift.Gradient.Closed.LiftGradient
public import SigmaModel.Proofs.Lift.OffsetZeros.Closed.LiftOffsetBound
public import SigmaModel.Proofs.Lift.OneSmooth.Proof
public import SigmaModel.Proofs.Lift.ProductError.Proof
public import SigmaModel.Proofs.Lift.ProductGradient.Closed.LiftProductGradient

/-! `LiftProductError.Stmt`: the inputs of `LiftProductError.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftProductError.Stmt` without open inputs. -/
theorem LiftProductError.proof : LiftProductError.Stmt :=
  LiftProductError.proof_of
    SigmaModel.LiftProductGradient.proof
    SigmaModel.LiftGradient.proof
    SigmaModel.LiftOneSmooth.proof
    SigmaModel.LiftOneError.proof
    SigmaModel.LiftOffsetBound.proof

end SigmaModel
