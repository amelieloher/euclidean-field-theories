module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.SquareTangent.Proof

/-! `SquareErrorTangent.Stmt`: the inputs of `SquareErrorTangent.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SquareErrorTangent.Stmt` without open inputs. -/
theorem SquareErrorTangent.proof : SquareErrorTangent.Stmt :=
  SquareErrorTangent.proof_of
    SigmaModel.LargeStep.proof

end SigmaModel
