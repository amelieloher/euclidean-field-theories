module

public import SigmaModel.Proofs.Drift.FiniteDeterminant.Proof
public import SigmaModel.Proofs.Obs.Covariance.Covariance

/-! `DriftFiniteDeterminant.Stmt`: the inputs of `DriftFiniteDeterminant.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DriftFiniteDeterminant.Stmt` without open inputs. -/
theorem DriftFiniteDeterminant.proof : DriftFiniteDeterminant.Stmt :=
  DriftFiniteDeterminant.proof_of
    SigmaModel.Covariance.proof

end SigmaModel
