module

public import SigmaModel.Proofs.Exp.Integral.Assembly
public import SigmaModel.Proofs.Exp.Integral.Closed.SelectionIntegral
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.LocalTerms.Closed.LocalTerms
public import SigmaModel.Proofs.Exp.LocalTerms.Closed.OldLabels
public import SigmaModel.Proofs.Exp.LocalTerms.Closed.SingleLabels
public import SigmaModel.Proofs.Exp.MatrixTerms.Closed.MatrixTerms
public import SigmaModel.Proofs.Exp.PolynomialTerms.Closed.PolynomialTerms
public import SigmaModel.Proofs.Exp.ResidualTerms.Closed.ResidualTerms
public import SigmaModel.Proofs.Exp.TailTerms.Closed.TailTerms

/-! `SelectionBound.Stmt`: the inputs of `SelectionBound.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SelectionBound.Stmt` without open inputs. -/
theorem SelectionBound.proof : SelectionBound.Stmt :=
  SelectionBound.proof_of
    SigmaModel.LargeStep.proof
    SigmaModel.LocalTerms.proof
    SigmaModel.MatrixTerms.proof
    SigmaModel.ResidualTerms.proof
    SigmaModel.TailTerms.proof
    SigmaModel.PolynomialTerms.proof
    SigmaModel.OldLabels.proof
    SigmaModel.SingleLabels.proof
    SigmaModel.SelectionIntegral.proof

end SigmaModel
