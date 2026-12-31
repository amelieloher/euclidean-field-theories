module

public import SigmaModel.Proofs.Hist.ForcedLast.Proof
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import SigmaModel.Proofs.Hist.Omission.Site

/-! `HistorySiteOmission.Stmt`: the inputs of `HistorySiteOmission.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistorySiteOmission.Stmt` without open inputs. -/
theorem HistorySiteOmission.proof : HistorySiteOmission.Stmt :=
  HistorySiteOmission.proof_of
    SigmaModel.HistoryForcedLast.proof
    SigmaModel.HistoryJointLaw.proof

end SigmaModel
