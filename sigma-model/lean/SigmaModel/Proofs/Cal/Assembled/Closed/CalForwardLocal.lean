module

public import SigmaModel.Proofs.Cal.Assembled.CalForwardLocal
public import SigmaModel.Proofs.Cal.ForwardCompose.Proof
public import SigmaModel.Proofs.Cal.ForwardStage.Closed.CalForwardStage

/-! `CalForwardLocal.Stmt`: the inputs of `CalForwardLocal.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalForwardLocal.Stmt` without open inputs. -/
theorem CalForwardLocal.proof : CalForwardLocal.Stmt :=
  CalForwardLocal.proof_of
    SigmaModel.CalForwardStage.proof
    SigmaModel.CalForwardCompose.proof

end SigmaModel
