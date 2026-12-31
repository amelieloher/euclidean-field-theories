module

public import SigmaModel.Proofs.Exp.BondTerms.Closed.TermsSmall
public import SigmaModel.Proofs.Exp.FarResidual.Closed.FarBounds
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.LocalTerms.LocalTerms
public import SigmaModel.Proofs.Exp.SquareNormal.Closed.SquareError

/-! `LocalTerms.Stmt`: the inputs of `LocalTerms.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocalTerms.Stmt` without open inputs. -/
theorem LocalTerms.proof : LocalTerms.Stmt :=
  LocalTerms.proof_of
    SigmaModel.LargeStep.proof
    SigmaModel.SquareError.proof
    SigmaModel.FarBounds.proof
    SigmaModel.TermsSmall.proof

end SigmaModel
