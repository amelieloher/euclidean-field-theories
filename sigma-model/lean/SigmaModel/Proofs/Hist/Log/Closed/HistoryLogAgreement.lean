module

public import SigmaModel.Proofs.Hist.Insertion.Polynomial
public import SigmaModel.Proofs.Hist.Log.Closed.HistoryJetAgreement
public import SigmaModel.Proofs.Hist.Log.Closed.HistoryJetFactorization
public import SigmaModel.Proofs.Hist.Log.Logarithm
public import SigmaModel.Proofs.Prob.LogJets.Cancellation
public import SigmaModel.Proofs.Prob.LogJets.Lipschitz

/-! `HistoryLogAgreement.Stmt`: the inputs of `HistoryLogAgreement.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryLogAgreement.Stmt` without open inputs. -/
theorem HistoryLogAgreement.proof : HistoryLogAgreement.Stmt :=
  HistoryLogAgreement.proof_of
    SigmaModel.HistoryJetAgreement.proof
    SigmaModel.HistoryJetFactorization.proof
    SigmaModel.HistoryLogPolynomial.proof
    SigmaModel.ProbLogJetCancellation.proof
    SigmaModel.ProbLogJetLipschitz.proof

end SigmaModel
