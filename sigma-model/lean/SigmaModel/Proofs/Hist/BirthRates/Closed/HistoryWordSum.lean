module

public import SigmaModel.Proofs.Hist.BirthRates.WordSum
public import SigmaModel.Proofs.Hist.WordCount.Proof

/-! `HistoryWordSum.Stmt` (P2:L2037–2040): the input of `HistoryWordSum.proof_of` is proved. -/

public section

namespace SigmaModel

/-- `HistoryWordSum.Stmt` without open inputs. -/
theorem HistoryWordSum.proof : HistoryWordSum.Stmt :=
  HistoryWordSum.proof_of HistoryWordCount.proof

end SigmaModel
