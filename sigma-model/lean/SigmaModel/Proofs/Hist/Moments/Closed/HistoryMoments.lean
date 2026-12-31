module

public import SigmaModel.Proofs.Hist.BirthRates.Closed.HistoryWordSum
public import SigmaModel.Proofs.Hist.BirthRates.Rates
public import SigmaModel.Proofs.Hist.Moments.Proof

/-! `HistoryMoments.Stmt`: the inputs of `HistoryMoments.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryMoments.Stmt` without open inputs. -/
theorem HistoryMoments.proof : HistoryMoments.Stmt :=
  HistoryMoments.proof_of
    SigmaModel.HistoryWordSum.proof
    SigmaModel.HistoryBirthRates.proof

end SigmaModel
