module

public import SigmaModel.Proofs.Exp.MatrixDomain.Closed.RestrictedMatrixWalkDomain
public import SigmaModel.Proofs.Exp.Walks.Matrix
public import SigmaModel.Proofs.Exp.WindowDomain.Closed.RestrictedWindowDomain

/-! `MatrixWalkConvergence.Stmt`: the inputs of `MatrixWalkConvergence.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MatrixWalkConvergence.Stmt` without open inputs. -/
theorem MatrixWalkConvergence.proof : MatrixWalkConvergence.Stmt :=
  MatrixWalkConvergence.proof_of
    SigmaModel.RestrictedMatrixWalkDomain.proof
    SigmaModel.RestrictedWindowDomain.proof

end SigmaModel
