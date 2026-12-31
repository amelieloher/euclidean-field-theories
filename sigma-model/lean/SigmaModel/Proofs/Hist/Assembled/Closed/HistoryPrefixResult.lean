module

public import SigmaModel.Proofs.Hist.Assembled.HistoryPrefixResult
public import SigmaModel.Proofs.Hist.PrefixEndpoints.Closed.HistoryPrefixEndpoints
public import SigmaModel.Proofs.Hist.PrefixOrder.Proof
public import SigmaModel.Proofs.Hist.PrefixPaths.Paths

/-! `HistoryPrefixResult.Stmt`: the inputs of `HistoryPrefixResult.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryPrefixResult.Stmt` without open inputs. -/
theorem HistoryPrefixResult.proof : HistoryPrefixResult.Stmt :=
  HistoryPrefixResult.proof_of
    SigmaModel.HistoryPrefixOrder.proof
    SigmaModel.HistoryPrefixEndpoints.proof
    SigmaModel.HistoryPrefixPaths.proof

end SigmaModel
