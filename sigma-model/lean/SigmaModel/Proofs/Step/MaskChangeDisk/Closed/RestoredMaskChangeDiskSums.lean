module

public import SigmaModel.Proofs.Exp.CoverChanges.Closed.ExpLogDisk
public import SigmaModel.Proofs.Step.Away.EnergyTerms
public import SigmaModel.Proofs.Step.MaskChangeDisk.Proof

/-! `RestoredMaskChangeDiskSums.Stmt`: the inputs of `RestoredMaskChangeDiskSums.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RestoredMaskChangeDiskSums.Stmt` without open inputs. -/
theorem RestoredMaskChangeDiskSums.proof : RestoredMaskChangeDiskSums.Stmt :=
  RestoredMaskChangeDiskSums.proof_of
    SigmaModel.ExpLogDisk.proof
    SigmaModel.EnergyTerms.proof

end SigmaModel
