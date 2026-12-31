module

public import SigmaModel.Proofs.Exp.BondTerms.Bond
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep

/-! `BondTermsSmall.Stmt`: the inputs of `BondTermsSmall.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `BondTermsSmall.Stmt` without open inputs. -/
theorem BondTermsSmall.proof : BondTermsSmall.Stmt :=
  BondTermsSmall.proof_of
    SigmaModel.LargeStep.proof

end SigmaModel
