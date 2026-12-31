module

public import SigmaModel.Proofs.Step.FormalBounds.Assembly
public import SigmaModel.Proofs.Step.WindowMoments.Assembly
public import SigmaModel.Proofs.Step.WindowRetained.Proof
public import SigmaModel.Proofs.Step.WindowTail.Closed.LowWindowTailBound

/-! `LowWindowComparison.Stmt`: the inputs of `LowWindowComparison.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LowWindowComparison.Stmt` without open inputs. -/
theorem LowWindowComparison.proof : LowWindowComparison.Stmt :=
  LowWindowComparison.proof_of
    SigmaModel.LowWindowRetainedBound.proof
    SigmaModel.LowWindowTailBound.proof
    SigmaModel.FormalBounds.proof

end SigmaModel
