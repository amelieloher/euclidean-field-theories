module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.LocalTerms.Closed.LocalTerms
public import SigmaModel.Proofs.Exp.MarkedJet.Closed.MarkedJet
public import SigmaModel.Proofs.Exp.MatrixTerms.Closed.MatrixTerms
public import SigmaModel.Proofs.Exp.PolynomialTerms.Closed.PolynomialTerms
public import SigmaModel.Proofs.Exp.ResidualTerms.Closed.ResidualTerms
public import SigmaModel.Proofs.Exp.TailTerms.Closed.TailTerms
public import SigmaModel.Proofs.Exp.WeightLaw.Proof

/-! `WeightLawContinuity.Stmt`: the inputs of `WeightLawContinuity.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `WeightLawContinuity.Stmt` without open inputs. -/
theorem WeightLawContinuity.proof : WeightLawContinuity.Stmt :=
  WeightLawContinuity.proof_of
    SigmaModel.LargeStep.proof
    SigmaModel.LocalTerms.proof
    SigmaModel.MatrixTerms.proof
    SigmaModel.ResidualTerms.proof
    SigmaModel.TailTerms.proof
    SigmaModel.PolynomialTerms.proof
    SigmaModel.MarkedJet.proof

end SigmaModel
