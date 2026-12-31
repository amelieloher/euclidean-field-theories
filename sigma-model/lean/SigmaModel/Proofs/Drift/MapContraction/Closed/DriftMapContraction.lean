module

public import SigmaModel.Proofs.Drift.MapContraction.Proof
public import SigmaModel.Proofs.Drift.MapMatching.Closed.DriftFormalMap
public import SigmaModel.Proofs.Drift.OneStep.Proof
public import SigmaModel.Proofs.Drift.Triangular.Decay
public import SigmaModel.Proofs.Obs.Covariance.Covariance
public import SigmaModel.Proofs.Obs.Difference.CovarianceDifference
public import SigmaModel.Proofs.Obs.Difference.FreeDifferenceContract
public import SigmaModel.Proofs.Obs.Difference.InverseFormDifference
public import SigmaModel.Proofs.Obs.Isometry.Isometry
public import SigmaModel.Proofs.Step.BoxComparison.Closed.FormalBox

/-! `DriftMapContraction.Stmt`: the inputs of `DriftMapContraction.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DriftMapContraction.Stmt` without open inputs. -/
theorem DriftMapContraction.proof : DriftMapContraction.Stmt :=
  DriftMapContraction.proof_of
    SigmaModel.DriftMapOneStepBounds.proof
    SigmaModel.DriftFormalMap.proof
    SigmaModel.FormalBox.proof
    SigmaModel.DriftTriangularDecay.proof
    SigmaModel.Covariance.proof
    SigmaModel.Isometry.proof
    SigmaModel.FreeDifferenceContract.proof
    SigmaModel.InverseFormDifference.proof
    SigmaModel.CovarianceDifference.proof

end SigmaModel
