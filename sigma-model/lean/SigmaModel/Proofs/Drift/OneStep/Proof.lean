module

public import SigmaModel.Proofs.Drift.OneStep.Assemble
import SigmaModel.Proofs.Drift.Schur.Proof
import SigmaModel.Proofs.Drift.MapRegularity.Proof
import SigmaModel.Proofs.Drift.HighPrediction.Closed.DriftHighPrediction
import SigmaModel.Proofs.Drift.FoldingJets.Proof

/-!
# DriftMapOneStepBounds

L2375–L2422. The six one-step estimates follow from the
Schur, correction regularity, high prediction and folding jet bounds.
-/

public section

namespace SigmaModel

theorem DriftMapOneStepBounds.proof : DriftMapOneStepBounds.Stmt :=
  DriftMapOneStepBounds.assemble DriftSchurBounds.proof DriftMapRegularity.proof
    DriftHighPrediction.proof DriftMapFoldingJets.proof

end SigmaModel
