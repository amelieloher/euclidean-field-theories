module

public import SigmaModel.Proofs.Hist.BirthRates.Closed.HistoryWordSum
public import SigmaModel.Proofs.Hist.BirthRates.Rates
public import SigmaModel.Proofs.Hist.RateRows.Proof

/-! `HistoryRateRows.Stmt`: the inputs of `HistoryRateRows.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryRateRows.Stmt` without open inputs. -/
theorem HistoryRateRows.proof : HistoryRateRows.Stmt :=
  HistoryRateRows.proof_of
    SigmaModel.HistoryBirthRates.proof
    SigmaModel.HistoryWordSum.proof

end SigmaModel
