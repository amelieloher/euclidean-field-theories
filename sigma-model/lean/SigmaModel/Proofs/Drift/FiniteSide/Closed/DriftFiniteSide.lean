module

public import SigmaModel.Proofs.Drift.FiniteSide.Proof
public import SigmaModel.Proofs.Drift.SquarePrefix.SquarePrefix
public import SigmaModel.Proofs.Obs.Covariance.Covariance

/-! `DriftFiniteSide.Stmt`: the inputs of `DriftFiniteSide.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DriftFiniteSide.Stmt` without open inputs. -/
theorem DriftFiniteSide.proof : DriftFiniteSide.Stmt :=
  DriftFiniteSide.proof_of
    SigmaModel.SquarePrefix.proof
    SigmaModel.Covariance.proof

end SigmaModel
