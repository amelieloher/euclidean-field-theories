module

public import SigmaModel.Statements.Lift.Assembly

/-! LiftProductTogether, L4240–L4247: assembly of the two estimates for the same family. -/

public section

namespace SigmaModel

theorem LiftProductTogether.proof_of (hGrad : LiftProductGradient.Stmt)
    (hError : LiftProductError.Stmt) : LiftProductTogether.Stmt :=
  liftProductTogether_of_parts hGrad hError

end SigmaModel
