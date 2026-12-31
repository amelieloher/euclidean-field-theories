module

public import SigmaModel.Proofs.Hist.BirthRates.Closed.HistoryWordSum
public import SigmaModel.Proofs.Hist.BirthRates.Rates
public import SigmaModel.Proofs.Hist.InverseExists.Closed.HistoryInverseExists
public import SigmaModel.Proofs.Hist.Oscillation.Estimate
public import SigmaModel.Proofs.Hist.Restriction.Covariance
public import SigmaModel.Proofs.Hist.WordCount.Proof

/-! `HistoryLocalCovariance.Stmt`: the inputs of `HistoryLocalCovariance.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryLocalCovariance.Stmt` without open inputs. -/
theorem HistoryLocalCovariance.proof : HistoryLocalCovariance.Stmt :=
  HistoryLocalCovariance.proof_of
    SigmaModel.HistoryInverseExists.proof
    SigmaModel.HistoryInverseOscillation.proof
    SigmaModel.HistoryBirthRates.proof
    SigmaModel.HistoryWordSum.proof
    SigmaModel.HistoryWordCount.proof

end SigmaModel
