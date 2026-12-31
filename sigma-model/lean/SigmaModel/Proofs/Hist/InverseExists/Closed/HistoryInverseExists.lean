module

public import SigmaModel.Proofs.Hist.Balance.Generator
public import SigmaModel.Proofs.Hist.BirthRates.Rates
public import SigmaModel.Proofs.Hist.InverseExists.Proof
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.RateRows.Closed.HistoryRateRows

/-! `HistoryInverseExists.Stmt`: the inputs of `HistoryInverseExists.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryInverseExists.Stmt` without open inputs. -/
theorem HistoryInverseExists.proof : HistoryInverseExists.Stmt :=
  HistoryInverseExists.proof_of
    SigmaModel.HistoryNormalisation.proof
    SigmaModel.HistoryBirthRates.proof
    SigmaModel.HistoryRateRows.proof
    SigmaModel.HistoryGeneratorBalance.proof

end SigmaModel
