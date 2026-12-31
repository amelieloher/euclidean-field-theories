module

public import SigmaModel.Proofs.Hist.Reconstruction.Restricted
public import SigmaModel.Proofs.Hist.RunLaw.Proof

/-!
# `HistoryRestrictedRun.proof` (P2:L1781, L4622–4628)

`HistoryRestrictedRun.proof_of` with the full run law `HistoryRunLaw.proof`.
-/

public section

namespace SigmaModel

/-- P2:L1781, L4622–4628. -/
theorem HistoryRestrictedRun.proof : HistoryRestrictedRun.Stmt :=
  HistoryRestrictedRun.proof_of HistoryRunLaw.proof

end SigmaModel
