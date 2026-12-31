module

public import SigmaModel.Proofs.Hist.Interleaving.Main
public import SigmaModel.Proofs.Hist.RunLaw.Assembly

/-!
# `HistoryRunLaw.Stmt` (u.hist.termination, P2:L1781, L1823–1833, L1883)

The finite word law is a probability which keeps the incoming law, its words are supported and
terminate, and the recorded collection recovers the initial state.
-/

public section

namespace SigmaModel

/-- u.hist.termination, P2:L1781, L1823–1833, L1883. -/
theorem HistoryRunLaw.proof : HistoryRunLaw.Stmt :=
  HistoryRunLaw.proof_of HistoryInterleaving.proof

end SigmaModel
