module

public import SigmaModel.Proofs.Exp.FreeGaussian.Integral
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.MatrixDomain.Closed.RestrictedMatrixWalkDomain

/-! `FreeIntegral.Stmt`: the inputs of `FreeIntegral.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FreeIntegral.Stmt` without open inputs. -/
theorem FreeIntegral.proof : FreeIntegral.Stmt :=
  FreeIntegral.proof_of
    SigmaModel.RestrictedMatrixWalkDomain.proof
    SigmaModel.LargeStep.proof

end SigmaModel
