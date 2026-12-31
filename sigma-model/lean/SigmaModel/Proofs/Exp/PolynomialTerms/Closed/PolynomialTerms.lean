module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.PolynomialTerms.Proof

/-! `PolynomialTerms.Stmt`: the inputs of `PolynomialTerms.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PolynomialTerms.Stmt` without open inputs. -/
theorem PolynomialTerms.proof : PolynomialTerms.Stmt :=
  PolynomialTerms.proof_of
    SigmaModel.LargeStep.proof

end SigmaModel
