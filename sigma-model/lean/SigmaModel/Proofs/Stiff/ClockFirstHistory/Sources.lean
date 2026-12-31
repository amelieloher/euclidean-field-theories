module

public import SigmaModel.Proofs.Hist.Log.Logarithm
public import SigmaModel.Proofs.Hist.Log.Factorization
public import SigmaModel.Proofs.Hist.Log.Agreement
public import SigmaModel.Proofs.Hist.Insertion.Polynomial
public import SigmaModel.Proofs.Hist.Insertion.Smallness
public import SigmaModel.Proofs.Hist.JetInsertion.Main
public import SigmaModel.Proofs.Hist.JetLocalisation.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.Restriction.Closed.HistoryLocalCovariance
public import SigmaModel.Proofs.Hist.LocalAgreement.Closed.HistoryLocalAgreement
public import SigmaModel.Proofs.Prob.LogJets.Cancellation
public import SigmaModel.Proofs.Prob.LogJets.Lipschitz

/-!
# The bounds of the logarithmic derivatives, without hypotheses

For `ClockFirstHistory` (P2:L2440–2463). `HistoryLogDecay` and `HistoryLogAgreement`
(P2:L2200–2208) are assembled from the proved parts of p.hist.log.
-/

public section

namespace SigmaModel.ClockFirstHistory

theorem jetFactorization : HistoryJetFactorization.Stmt :=
  HistoryJetFactorization.proof_of HistoryNormalisation.proof HistoryJetInsertion.proof
    HistoryInsertionSmallness.proof HistoryJetLocalisation.proof HistoryLocalCovariance.proof

theorem logDecay : HistoryLogDecay.Stmt :=
  HistoryLogDecay.proof_of jetFactorization HistoryLogPolynomial.proof
    ProbLogJetCancellation.proof ProbLogJetLipschitz.proof

theorem logAgreement : HistoryLogAgreement.Stmt :=
  HistoryLogAgreement.proof_of
    (HistoryJetAgreement.proof_of HistoryNormalisation.proof HistoryJetInsertion.proof
      HistoryInsertionSmallness.proof HistoryJetLocalisation.proof HistoryLocalAgreement.proof)
    jetFactorization HistoryLogPolynomial.proof ProbLogJetCancellation.proof
    ProbLogJetLipschitz.proof

end SigmaModel.ClockFirstHistory
