module

public import SigmaModel.Proofs.Count.Common.Kernels
public import SigmaModel.Proofs.Obs.Covariance.Covariance
public import SigmaModel.Proofs.Obs.Difference.CovarianceDifference
public import SigmaModel.Proofs.Obs.Difference.FreeDifferenceContract
public import SigmaModel.Proofs.Obs.Difference.InverseFormDifference
public import SigmaModel.Proofs.Obs.Isometry.Isometry

/-! `CountCommonKernels.Stmt`: the inputs of `CountCommonKernels.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountCommonKernels.Stmt` without open inputs. -/
theorem CountCommonKernels.proof : CountCommonKernels.Stmt :=
  CountCommonKernels.proof_of
    SigmaModel.Covariance.proof
    SigmaModel.Isometry.proof
    SigmaModel.FreeDifferenceContract.proof
    SigmaModel.InverseFormDifference.proof
    SigmaModel.CovarianceDifference.proof

end SigmaModel
