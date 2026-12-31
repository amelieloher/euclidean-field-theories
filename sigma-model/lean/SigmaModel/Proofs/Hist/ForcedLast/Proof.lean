module

public import SigmaModel.Proofs.Hist.ForcedLast.Assembly
public import SigmaModel.Proofs.Hist.RunLaw.Proof
public import SigmaModel.Proofs.Hist.Interleaving.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.InverseSupport.Main
public import SigmaModel.Proofs.Hist.Reconstruction.SupportedTheorem

/-!
# `HistoryForcedLast.proof` (P2:L1883–1890, L1787–1800, L1839–1864)

The statements used by `HistoryForcedLast.proof_of` are discharged by their proofs.
-/

public section

namespace SigmaModel

/-- The omitted density is the sum of the laws of the runs with imposed last
successes. -/
theorem HistoryForcedLast.proof : HistoryForcedLast.Stmt :=
  HistoryForcedLast.proof_of HistoryRunLaw.proof HistoryInterleaving.proof
    HistoryNormalisation.proof HistoryInverseSupport.proof
    HistorySupportedReconstruction.proof

end SigmaModel
