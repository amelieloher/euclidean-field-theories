module

public import SigmaModel.Statements.Exp.PredictionAssembly
public import SigmaModel.Proofs.Exp.SquareNormal.Contraction
public import SigmaModel.Proofs.Exp.SquareNormal.Normal

/-!
# SquareError (L1342–L1346, L1370–L1376)

Combine the two component estimates at the same regular step using the checked assembly.
-/

public section

namespace SigmaModel

theorem SquareError.proof_of (hS : LargeStep.Stmt) (hT : SquareErrorTangent.Stmt) :
    SquareError.Stmt :=
  squareError hS hT (SquareErrorNormal.proof_of hS) SquareErrorContraction.proof

end SigmaModel
