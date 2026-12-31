module

public import SigmaModel.Proofs.Exp.CoverChanges.Closed.ExpLogDisk
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Step.ChangeBounds.Proof
public import SigmaModel.Proofs.Step.Nominal.Closed.NominalTerms
public import SigmaModel.Proofs.Step.RawError.Closed.RawError
public import SigmaModel.Proofs.Step.RestoreBounds.Proof

/-! `ChangeBounds.Stmt`: the inputs of `ChangeBounds.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ChangeBounds.Stmt` without open inputs. -/
theorem ChangeBounds.proof : ChangeBounds.Stmt :=
  ChangeBounds.proof_of
    SigmaModel.ExpLogDisk.proof
    SigmaModel.RawError.proof
    SigmaModel.RestoreBounds.proof
    SigmaModel.NominalTerms.proof
    SigmaModel.LargeStep.proof

end SigmaModel
