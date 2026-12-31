module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Step.FormalBounds.Assembly
public import SigmaModel.Proofs.Step.LowKernels.Connected

/-! `LowKernelConnected.Stmt`: the inputs of `LowKernelConnected.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LowKernelConnected.Stmt` without open inputs. -/
theorem LowKernelConnected.proof : LowKernelConnected.Stmt :=
  LowKernelConnected.proof_of
    SigmaModel.LargeStep.proof
    SigmaModel.FormalBounds.proof

end SigmaModel
