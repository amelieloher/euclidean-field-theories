module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.MatrixDomain.Closed.RestrictedMatrixWalkDomain
public import SigmaModel.Proofs.Exp.ResidualTerms.Proof

/-! `ResidualTerms.Stmt`: the inputs of `ResidualTerms.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ResidualTerms.Stmt` without open inputs. -/
theorem ResidualTerms.proof : ResidualTerms.Stmt :=
  ResidualTerms.proof_of
    SigmaModel.RestrictedMatrixWalkDomain.proof
    SigmaModel.LargeStep.proof

end SigmaModel
