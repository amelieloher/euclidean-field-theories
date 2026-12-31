module

public import SigmaModel.Proofs.Exp.BondTerms.Terms
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep

/-! `TermsSmall.Stmt`: the inputs of `TermsSmall.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TermsSmall.Stmt` without open inputs. -/
theorem TermsSmall.proof : TermsSmall.Stmt :=
  TermsSmall.proof_of
    SigmaModel.LargeStep.proof

end SigmaModel
