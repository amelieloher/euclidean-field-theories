module

public import SigmaModel.Proofs.Cal.TiltProjection.Proof
public import SigmaModel.Proofs.Hist.Balance.Insertion
public import SigmaModel.Proofs.Hist.BirthRates.Closed.HistoryWordSum
public import SigmaModel.Proofs.Hist.BirthRates.Rates
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Tilt.Assembled.TiltFailRuns
public import SigmaModel.Proofs.Tilt.Assembled.TiltReferenceIncoming
public import SigmaModel.Proofs.Tilt.Fail.Paired
public import SigmaModel.Proofs.Tilt.OneFail.Deletion
public import SigmaModel.Proofs.Tilt.OneFail.Iteration

/-! `TiltFailRuns.Stmt`: the inputs of `TiltFailRuns.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltFailRuns.Stmt` without open inputs. -/
theorem TiltFailRuns.proof : TiltFailRuns.Stmt :=
  TiltFailRuns.proof_of
    SigmaModel.TiltOneFail.proof
    SigmaModel.TiltMultiFail.proof
    SigmaModel.TiltFail.proof
    SigmaModel.HistoryNormalisation.proof
    SigmaModel.HistoryInsertionBalance.proof
    SigmaModel.HistoryBirthRates.proof
    SigmaModel.HistoryWordSum.proof
    SigmaModel.CalTiltProjection.proof
    SigmaModel.TiltReferenceIncoming.proof

end SigmaModel
