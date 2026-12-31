module

public import SigmaModel.Proofs.Hist.MatchedAgreement.Main
public import SigmaModel.Proofs.Hist.Restriction.Closed.HistoryRestriction

/-! `HistoryMatchedAgreement.Stmt`: the inputs of `HistoryMatchedAgreement.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryMatchedAgreement.Stmt` without open inputs. -/
theorem HistoryMatchedAgreement.proof : HistoryMatchedAgreement.Stmt :=
  HistoryMatchedAgreement.proof_of
    SigmaModel.HistoryRestriction.proof

end SigmaModel
