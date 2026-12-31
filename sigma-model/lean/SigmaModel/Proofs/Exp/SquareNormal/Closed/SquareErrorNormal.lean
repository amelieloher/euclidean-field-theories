module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.SquareNormal.Normal

/-! `SquareErrorNormal.Stmt`: the inputs of `SquareErrorNormal.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SquareErrorNormal.Stmt` without open inputs. -/
theorem SquareErrorNormal.proof : SquareErrorNormal.Stmt :=
  SquareErrorNormal.proof_of
    SigmaModel.LargeStep.proof

end SigmaModel
