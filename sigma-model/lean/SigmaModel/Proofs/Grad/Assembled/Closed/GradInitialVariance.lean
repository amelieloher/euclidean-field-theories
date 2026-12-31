module

public import SigmaModel.Proofs.Grad.Assembled.GradInitialVariance
public import SigmaModel.Proofs.Grad.InitialRemoval.Proof
public import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryInitialKernel
public import SigmaModel.Proofs.Hist.InverseEnergy.Proof
public import SigmaModel.Proofs.Hist.InverseExists.Closed.HistoryInverseExists
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof

/-! `GradInitialVariance.Stmt`: the inputs of `GradInitialVariance.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradInitialVariance.Stmt` without open inputs. -/
theorem GradInitialVariance.proof : GradInitialVariance.Stmt :=
  GradInitialVariance.proof_of
    SigmaModel.HistoryInitialKernel.proof
    SigmaModel.HistoryJointLaw.proof
    SigmaModel.HistoryNormalisation.proof
    SigmaModel.HistoryInverseExists.proof
    SigmaModel.HistoryInverseEnergy.proof
    SigmaModel.GradInitialRemoval.proof

end SigmaModel
