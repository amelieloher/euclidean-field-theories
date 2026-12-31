module

public import SigmaModel.Proofs.Hist.EndKernels.Initial
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof

/-! `HistoryInitialKernel.Stmt`: the inputs of `HistoryInitialKernel.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `HistoryInitialKernel.Stmt` without open inputs. -/
theorem HistoryInitialKernel.proof : HistoryInitialKernel.Stmt :=
  HistoryInitialKernel.proof_of
    SigmaModel.HistoryNormalisation.proof
    SigmaModel.HistoryJointLaw.proof

end SigmaModel
