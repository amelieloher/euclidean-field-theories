module

public import SigmaModel.Proofs.Hist.Insertion.Polynomial
public import SigmaModel.Proofs.Hist.Log.Closed.HistoryJetFactorization
public import SigmaModel.Proofs.Hist.Log.Logarithm
public import SigmaModel.Proofs.Prob.LogJets.Cancellation
public import SigmaModel.Proofs.Prob.LogJets.Lipschitz

/-! `HistoryLogDecay.Stmt`: the inputs of `HistoryLogDecay.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryLogDecay.Stmt` without open inputs. -/
theorem HistoryLogDecay.proof : HistoryLogDecay.Stmt :=
  HistoryLogDecay.proof_of
    SigmaModel.HistoryJetFactorization.proof
    SigmaModel.HistoryLogPolynomial.proof
    SigmaModel.ProbLogJetCancellation.proof
    SigmaModel.ProbLogJetLipschitz.proof

end SigmaModel
