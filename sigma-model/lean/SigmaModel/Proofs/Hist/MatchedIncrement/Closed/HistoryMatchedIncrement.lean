module

public import SigmaModel.Proofs.Hist.MatchedIncrement.Proof
public import SigmaModel.Proofs.Hist.Balance.Generator
public import SigmaModel.Proofs.Hist.BirthRates.Closed.HistoryWordSum
public import SigmaModel.Proofs.Hist.BirthRates.Rates
public import SigmaModel.Proofs.Hist.InverseExists.Proof
public import SigmaModel.Proofs.Hist.LocalAgreement.Agreement
public import SigmaModel.Proofs.Hist.Moments.Proof
public import SigmaModel.Proofs.Hist.Oscillation.Estimate
public import SigmaModel.Proofs.Hist.RateRows.Proof
public import SigmaModel.Proofs.Hist.Restriction.Restriction

/-!
`HistoryMatchedIncrement.Stmt` (l.hist.local/increments, P2:L2148–2154, L2182–2192):
the inputs of `HistoryMatchedIncrement.proof_of` follow from statements proved in the tree.
-/

public section

namespace SigmaModel

/-- `HistoryMatchedIncrement.Stmt` without open inputs. -/
theorem HistoryMatchedIncrement.proof : HistoryMatchedIncrement.Stmt := by
  have hRows : HistoryRateRows.Stmt :=
    HistoryRateRows.proof_of HistoryBirthRates.proof HistoryWordSum.proof
  have hMom : HistoryMoments.Stmt :=
    HistoryMoments.proof_of HistoryWordSum.proof HistoryBirthRates.proof
  have hExists : HistoryInverseExists.Stmt :=
    HistoryInverseExists.proof_of HistoryNormalisation.proof HistoryBirthRates.proof hRows
      HistoryGeneratorBalance.proof
  have hRes : HistoryRestriction.Stmt :=
    HistoryRestriction.proof_of hExists HistoryInverseOscillation.proof
      HistoryBirthRates.proof HistoryWordSum.proof HistoryWordCount.proof
  exact HistoryMatchedIncrement.proof_of hRes (HistoryLocalAgreement.proof_of hRes hMom)

end SigmaModel
