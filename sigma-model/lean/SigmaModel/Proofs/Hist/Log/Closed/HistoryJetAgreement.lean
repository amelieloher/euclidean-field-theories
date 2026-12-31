module

public import SigmaModel.Proofs.Hist.Insertion.Smallness
public import SigmaModel.Proofs.Hist.JetInsertion.Main
public import SigmaModel.Proofs.Hist.JetLocalisation.Main
public import SigmaModel.Proofs.Hist.LocalAgreement.Closed.HistoryLocalAgreement
public import SigmaModel.Proofs.Hist.Log.Agreement
public import SigmaModel.Proofs.Hist.Normalisation.Proof

/-! `HistoryJetAgreement.Stmt`: the inputs of `HistoryJetAgreement.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryJetAgreement.Stmt` without open inputs. -/
theorem HistoryJetAgreement.proof : HistoryJetAgreement.Stmt :=
  HistoryJetAgreement.proof_of
    SigmaModel.HistoryNormalisation.proof
    SigmaModel.HistoryJetInsertion.proof
    SigmaModel.HistoryInsertionSmallness.proof
    SigmaModel.HistoryJetLocalisation.proof
    SigmaModel.HistoryLocalAgreement.proof

end SigmaModel
