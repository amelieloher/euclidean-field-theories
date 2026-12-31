module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.MatrixTerms.Proof

/-! `MatrixTerms.Stmt`: the inputs of `MatrixTerms.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MatrixTerms.Stmt` without open inputs. -/
theorem MatrixTerms.proof : MatrixTerms.Stmt :=
  MatrixTerms.proof_of
    SigmaModel.LargeStep.proof

end SigmaModel
