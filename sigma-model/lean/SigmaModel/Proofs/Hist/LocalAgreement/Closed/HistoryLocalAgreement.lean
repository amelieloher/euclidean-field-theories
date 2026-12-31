module

public import SigmaModel.Proofs.Hist.LocalAgreement.Agreement
public import SigmaModel.Proofs.Hist.Moments.Closed.HistoryMoments
public import SigmaModel.Proofs.Hist.Restriction.Closed.HistoryRestriction

/-! `HistoryLocalAgreement.Stmt`: the inputs of `HistoryLocalAgreement.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryLocalAgreement.Stmt` without open inputs. -/
theorem HistoryLocalAgreement.proof : HistoryLocalAgreement.Stmt :=
  HistoryLocalAgreement.proof_of
    SigmaModel.HistoryRestriction.proof
    SigmaModel.HistoryMoments.proof

end SigmaModel
