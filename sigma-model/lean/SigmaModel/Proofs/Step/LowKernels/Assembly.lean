module

public import SigmaModel.Proofs.Step.LowKernels.Rows
public import SigmaModel.Proofs.Step.LowKernels.Connected
public import SigmaModel.Proofs.Step.Evaluation.StepEvaluation
public import SigmaModel.Proofs.Step.Orders.Proof

/-! LowKernels, connected comparison and reduction to the two exact orders (L2050–L2066). -/

public section

namespace SigmaModel

theorem LowKernels.proof_of (hLarge : LargeStep.Stmt) (hBounds : FormalBounds.Stmt) :
    LowKernels.Stmt :=
  lowKernels (LowKernelConnected.proof_of hLarge hBounds) LowKernelRows.proof
    FormalOrders.proof StepEvaluation.proof

end SigmaModel
