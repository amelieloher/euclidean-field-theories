module

public import SigmaModel.Proofs.Hist.Insertion.Smallness
public import SigmaModel.Proofs.Hist.JetInsertion.Main
public import SigmaModel.Proofs.Hist.JetLocalisation.Main
public import SigmaModel.Proofs.Hist.Log.Factorization
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.Restriction.Closed.HistoryLocalCovariance

/-! `HistoryJetFactorization.Stmt`: the inputs of `HistoryJetFactorization.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryJetFactorization.Stmt` without open inputs. -/
theorem HistoryJetFactorization.proof : HistoryJetFactorization.Stmt :=
  HistoryJetFactorization.proof_of
    SigmaModel.HistoryNormalisation.proof
    SigmaModel.HistoryJetInsertion.proof
    SigmaModel.HistoryInsertionSmallness.proof
    SigmaModel.HistoryJetLocalisation.proof
    SigmaModel.HistoryLocalCovariance.proof

end SigmaModel
