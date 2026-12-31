module

public import SigmaModel.Statements.Count.Kernels
public import SigmaModel.Proofs.Obs.Grid.GridInstances
public import SigmaModel.Proofs.Obs.Fold.LaplaceForm
public import SigmaModel.Proofs.Obs.FreeStep.Proof

/-! # CountCommonKernels (L6773–L6821)
The common scalar and edge estimates follow from the free-tower assembly
applied to the three shifted towers.
-/

public section

namespace SigmaModel

theorem CountCommonKernels.proof_of (hCov : Covariance.Stmt) (hIso : Isometry.Stmt)
    (hContract : FreeDifferenceContract.Stmt) (hInverse : InverseFormDifference.Stmt)
    (hDiff : CovarianceDifference.Stmt) : CountCommonKernels.Stmt :=
  countCommonKernels GridInstances.proof LaplaceForm.proof FreeStep.proof hCov hIso
    hContract hInverse hDiff

end SigmaModel
