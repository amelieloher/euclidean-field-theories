module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Step.FormalBounds.Assembly
public import SigmaModel.Proofs.Step.LowKernels.Assembly

/-! `LowKernels.Stmt`: the inputs of `LowKernels.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LowKernels.Stmt` without open inputs. -/
theorem LowKernels.proof : LowKernels.Stmt :=
  LowKernels.proof_of
    SigmaModel.LargeStep.proof
    SigmaModel.FormalBounds.proof

end SigmaModel
