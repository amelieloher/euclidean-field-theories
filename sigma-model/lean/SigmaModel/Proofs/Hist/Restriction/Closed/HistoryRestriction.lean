module

public import SigmaModel.Proofs.Hist.BirthRates.Closed.HistoryWordSum
public import SigmaModel.Proofs.Hist.BirthRates.Rates
public import SigmaModel.Proofs.Hist.InverseExists.Closed.HistoryInverseExists
public import SigmaModel.Proofs.Hist.Oscillation.Estimate
public import SigmaModel.Proofs.Hist.Restriction.Restriction
public import SigmaModel.Proofs.Hist.WordCount.Proof

/-! `HistoryRestriction.Stmt`: the inputs of `HistoryRestriction.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryRestriction.Stmt` without open inputs. -/
theorem HistoryRestriction.proof : HistoryRestriction.Stmt :=
  HistoryRestriction.proof_of
    SigmaModel.HistoryInverseExists.proof
    SigmaModel.HistoryInverseOscillation.proof
    SigmaModel.HistoryBirthRates.proof
    SigmaModel.HistoryWordSum.proof
    SigmaModel.HistoryWordCount.proof

end SigmaModel
