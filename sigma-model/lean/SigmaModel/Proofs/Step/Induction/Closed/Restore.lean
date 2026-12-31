module

public import SigmaModel.Proofs.Exp.CoverChanges.Closed.ExpLogDisk
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Step.ChangeBounds.Closed.ChangeBounds
public import SigmaModel.Proofs.Step.Induction.Restore
public import SigmaModel.Proofs.Step.RawError.Closed.RawError
public import SigmaModel.Proofs.Step.RestoreBounds.Proof
public import SigmaModel.Proofs.Step.RestoreExponent.Closed.RestoreExponent
public import SigmaModel.Proofs.Step.Structure.Assembly

/-! `Restore.Stmt`: the inputs of `Restore.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `Restore.Stmt` without open inputs. -/
theorem Restore.proof : Restore.Stmt :=
  Restore.proof_of
    SigmaModel.ExpLogDisk.proof
    SigmaModel.RawError.proof
    SigmaModel.RestoreBounds.proof
    SigmaModel.RestoreStructure.proof
    SigmaModel.RestoreExponent.proof
    SigmaModel.ChangeBounds.proof
    SigmaModel.LargeStep.proof

end SigmaModel
