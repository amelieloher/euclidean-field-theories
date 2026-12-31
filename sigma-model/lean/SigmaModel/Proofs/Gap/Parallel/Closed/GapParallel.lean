module

public import SigmaModel.Proofs.Cal.Assembled.Closed.CalForwardLocal
public import SigmaModel.Proofs.Gap.Parallel.Proof

/-! `GapParallel.Stmt`: the inputs of `GapParallel.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapParallel.Stmt` without open inputs. -/
theorem GapParallel.proof : GapParallel.Stmt :=
  GapParallel.proof_of
    SigmaModel.CalForwardLocal.proof

end SigmaModel
