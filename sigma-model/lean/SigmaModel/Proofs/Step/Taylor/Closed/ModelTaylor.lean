module

public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Step.Taylor.Proof

/-! `ModelTaylor.Stmt`: the inputs of `ModelTaylor.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ModelTaylor.Stmt` without open inputs. -/
theorem ModelTaylor.proof : ModelTaylor.Stmt :=
  ModelTaylor.proof_of
    SigmaModel.LargeStep.proof

end SigmaModel
