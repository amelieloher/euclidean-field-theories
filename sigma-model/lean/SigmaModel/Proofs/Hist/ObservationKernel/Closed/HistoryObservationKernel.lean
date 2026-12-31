module

public import SigmaModel.Proofs.Hist.JointLaw.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.ObservationKernel.Main
public import SigmaModel.Proofs.Hist.RegularFactor.RegularIntegral

/-! `HistoryObservationKernel.Stmt`: the inputs of `HistoryObservationKernel.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryObservationKernel.Stmt` without open inputs. -/
theorem HistoryObservationKernel.proof : HistoryObservationKernel.Stmt :=
  HistoryObservationKernel.proof_of
    SigmaModel.HistoryNormalisation.proof
    SigmaModel.HistoryJointLaw.proof
    SigmaModel.HistoryRegularIntegral.proof

end SigmaModel
