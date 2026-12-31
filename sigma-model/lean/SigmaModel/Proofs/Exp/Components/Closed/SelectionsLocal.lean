module

public import SigmaModel.Proofs.Exp.Components.SelectionsLocal
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.WeightSplit.Closed.WeightSplit

/-! `SelectionsLocal.Stmt`: the inputs of `SelectionsLocal.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SelectionsLocal.Stmt` without open inputs. -/
theorem SelectionsLocal.proof : SelectionsLocal.Stmt :=
  SelectionsLocal.proof_of
    SigmaModel.WeightSplit.proof
    SigmaModel.LargeStep.proof

end SigmaModel
