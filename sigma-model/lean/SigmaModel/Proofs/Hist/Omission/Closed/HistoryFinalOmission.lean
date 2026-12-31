module

public import SigmaModel.Proofs.Hist.ForcedLast.Proof
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import SigmaModel.Proofs.Hist.Omission.Final

/-! `HistoryFinalOmission.Stmt`: the inputs of `HistoryFinalOmission.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryFinalOmission.Stmt` without open inputs. -/
theorem HistoryFinalOmission.proof : HistoryFinalOmission.Stmt :=
  HistoryFinalOmission.proof_of
    SigmaModel.HistoryForcedLast.proof
    SigmaModel.HistoryJointLaw.proof

end SigmaModel
