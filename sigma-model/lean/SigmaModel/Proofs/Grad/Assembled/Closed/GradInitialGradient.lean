module

public import SigmaModel.Proofs.Compact.Transfer.Reserved
public import SigmaModel.Proofs.Grad.Assembled.GradInitialGradient
public import SigmaModel.Proofs.Grad.HistoryBlock.Main
public import SigmaModel.Proofs.Grad.InitialRemoval.Proof
public import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryInitialKernel
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.Omission.Closed.HistorySiteOmission

/-! `GradInitialGradient.Stmt`: the inputs of `GradInitialGradient.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradInitialGradient.Stmt` without open inputs. -/
theorem GradInitialGradient.proof : GradInitialGradient.Stmt :=
  GradInitialGradient.proof_of
    SigmaModel.GradHistoryBlock.proof
    SigmaModel.GradInitialRemoval.proof
    SigmaModel.HistoryInitialKernel.proof
    SigmaModel.HistoryJointLaw.proof
    SigmaModel.HistoryNormalisation.proof
    SigmaModel.HistorySiteOmission.proof
    SigmaModel.CompactReservedBonds.proof

end SigmaModel
