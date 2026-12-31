module

public import SigmaModel.Proofs.Exp.FreeGaussian.Gaussian
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.MatrixDomain.Closed.RestrictedMatrixWalkDomain

/-! `FreeGaussianIntegral.Stmt`: the inputs of `FreeGaussianIntegral.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FreeGaussianIntegral.Stmt` without open inputs. -/
theorem FreeGaussianIntegral.proof : FreeGaussianIntegral.Stmt :=
  FreeGaussianIntegral.proof_of
    SigmaModel.RestrictedMatrixWalkDomain.proof
    SigmaModel.LargeStep.proof

end SigmaModel
