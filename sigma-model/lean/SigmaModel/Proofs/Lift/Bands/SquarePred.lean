module

public import SigmaModel.Statements.Lift.Assembly
public import SigmaModel.Proofs.Bg.Lp.Tools.MixedNorm

/-!
# Prediction square bounds

`LiftSquarePred` at L4170–L4174 and L4184–L4194 follows from Schur applied to the
folded prediction and the signed edge factorization.
-/

public section

namespace SigmaModel

theorem LiftSquarePred.proof_of (h : LiftPredMatrices.Stmt) : LiftSquarePred.Stmt :=
  liftSquarePred_of_matrices h Bg.MixedNorm.proof.2.2.1

end SigmaModel
