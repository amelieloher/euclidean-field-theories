module

public import SigmaModel.Proofs.Exp.Failure.Proof
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.LargeStep.Closed.Margins

/-! `FailureBound.Stmt`: the inputs of `FailureBound.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FailureBound.Stmt` without open inputs. -/
theorem FailureBound.proof : FailureBound.Stmt :=
  FailureBound.proof_of
    SigmaModel.Margins.proof
    SigmaModel.LargeStep.proof

end SigmaModel
