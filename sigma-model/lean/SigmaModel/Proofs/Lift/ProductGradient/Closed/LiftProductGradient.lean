module

public import SigmaModel.Proofs.Lift.Lag.Closed.LiftProductLag
public import SigmaModel.Proofs.Lift.ProductGradient.Gradient

/-! `LiftProductGradient.Stmt`: the inputs of `LiftProductGradient.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftProductGradient.Stmt` without open inputs. -/
theorem LiftProductGradient.proof : LiftProductGradient.Stmt :=
  LiftProductGradient.proof_of
    SigmaModel.LiftProductLag.proof

end SigmaModel
