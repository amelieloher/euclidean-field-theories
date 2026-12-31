module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.MatrixDomain.Domain
public import SigmaModel.Proofs.Exp.WindowDomain.Closed.RestrictedWindowDomain

/-! `RestrictedMatrixWalkDomain.Stmt`: the inputs of `RestrictedMatrixWalkDomain.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RestrictedMatrixWalkDomain.Stmt` without open inputs. -/
theorem RestrictedMatrixWalkDomain.proof : RestrictedMatrixWalkDomain.Stmt :=
  RestrictedMatrixWalkDomain.proof_of
    SigmaModel.RestrictedWindowDomain.proof
    SigmaModel.LargeStep.proof

end SigmaModel
