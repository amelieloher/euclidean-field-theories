module

public import SigmaModel.Proofs.Drift.OrdinaryTower.OrdinaryTower
public import SigmaModel.Proofs.Obs.Covariance.Covariance
public import SigmaModel.Proofs.Obs.Difference.CovarianceDifference
public import SigmaModel.Proofs.Obs.Difference.FreeDifferenceContract
public import SigmaModel.Proofs.Obs.Difference.InverseFormDifference
public import SigmaModel.Proofs.Obs.Isometry.Isometry
public import SigmaModel.Proofs.Obs.Valid.GeometryValid

/-! `OrdinaryTower.Stmt`: the inputs of `OrdinaryTower.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `OrdinaryTower.Stmt` without open inputs. -/
theorem OrdinaryTower.proof : OrdinaryTower.Stmt :=
  OrdinaryTower.proof_of
    SigmaModel.Covariance.proof
    SigmaModel.Isometry.proof
    SigmaModel.FreeDifferenceContract.proof
    SigmaModel.InverseFormDifference.proof
    SigmaModel.CovarianceDifference.proof
    SigmaModel.GeometryValid.proof

end SigmaModel
