module

public import SigmaModel.Proofs.Lift.ProductError.Closed.LiftProductError
public import SigmaModel.Proofs.Lift.ProductError.Together
public import SigmaModel.Proofs.Lift.ProductGradient.Closed.LiftProductGradient

/-! `LiftProductTogether.Stmt`: the inputs of `LiftProductTogether.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftProductTogether.Stmt` without open inputs. -/
theorem LiftProductTogether.proof : LiftProductTogether.Stmt :=
  LiftProductTogether.proof_of
    SigmaModel.LiftProductGradient.proof
    SigmaModel.LiftProductError.proof

end SigmaModel
