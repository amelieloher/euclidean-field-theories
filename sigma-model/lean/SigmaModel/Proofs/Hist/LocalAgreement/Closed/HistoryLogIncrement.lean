module

public import SigmaModel.Proofs.Hist.LocalAgreement.Closed.HistoryLocalAgreement
public import SigmaModel.Proofs.Hist.LocalAgreement.LogIncrement
public import SigmaModel.Proofs.Hist.Moments.Closed.HistoryMoments

/-! `HistoryLogIncrement.Stmt`: the inputs of `HistoryLogIncrement.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryLogIncrement.Stmt` without open inputs. -/
theorem HistoryLogIncrement.proof : HistoryLogIncrement.Stmt :=
  HistoryLogIncrement.proof_of
    SigmaModel.HistoryLocalAgreement.proof
    SigmaModel.HistoryMoments.proof

end SigmaModel
