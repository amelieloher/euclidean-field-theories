module

public import SigmaModel.Proofs.Hist.PrefixEndpoints.Proof
public import SigmaModel.Proofs.Hist.SelectedMarks.Proof

/-!
`HistoryPrefixEndpoints.Stmt` (l.hist.prefix/ends, P2:L1920–1924, L1939–1963):
the input of `HistoryPrefixEndpoints.proof_of` is proved in the tree.
-/

public section

namespace SigmaModel

/-- `HistoryPrefixEndpoints.Stmt` without open inputs. -/
theorem HistoryPrefixEndpoints.proof : HistoryPrefixEndpoints.Stmt :=
  HistoryPrefixEndpoints.proof_of HistorySelectedMarks.proof

end SigmaModel
