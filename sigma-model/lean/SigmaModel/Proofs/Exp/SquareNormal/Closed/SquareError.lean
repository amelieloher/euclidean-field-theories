module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.SquareNormal.Assembly
public import SigmaModel.Proofs.Exp.SquareTangent.Closed.SquareErrorTangent

/-! `SquareError.Stmt`: the inputs of `SquareError.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SquareError.Stmt` without open inputs. -/
theorem SquareError.proof : SquareError.Stmt :=
  SquareError.proof_of
    SigmaModel.LargeStep.proof
    SigmaModel.SquareErrorTangent.proof

end SigmaModel
