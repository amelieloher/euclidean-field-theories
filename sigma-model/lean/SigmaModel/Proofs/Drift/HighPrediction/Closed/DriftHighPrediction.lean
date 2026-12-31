module

public import SigmaModel.Proofs.Drift.HighPrediction.Proof
public import SigmaModel.Proofs.Drift.Schur.Proof

/-! `DriftHighPrediction.Stmt`: the inputs of `DriftHighPrediction.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DriftHighPrediction.Stmt` without open inputs. -/
theorem DriftHighPrediction.proof : DriftHighPrediction.Stmt :=
  DriftHighPrediction.proof_of
    SigmaModel.DriftSchurBounds.proof

end SigmaModel
