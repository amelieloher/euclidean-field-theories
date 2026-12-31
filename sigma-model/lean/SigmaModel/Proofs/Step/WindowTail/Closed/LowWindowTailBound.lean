module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Step.WindowTail.Assembly

/-! `LowWindowTailBound.Stmt`: the inputs of `LowWindowTailBound.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LowWindowTailBound.Stmt` without open inputs. -/
theorem LowWindowTailBound.proof : LowWindowTailBound.Stmt :=
  LowWindowTailBound.proof_of
    SigmaModel.LargeStep.proof

end SigmaModel
