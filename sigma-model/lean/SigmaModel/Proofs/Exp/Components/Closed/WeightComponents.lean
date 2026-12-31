module

public import SigmaModel.Proofs.Exp.Components.WeightComponents
public import SigmaModel.Proofs.Exp.WeightSplit.Closed.WeightSplit

/-! `WeightComponents.Stmt`: the inputs of `WeightComponents.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `WeightComponents.Stmt` without open inputs. -/
theorem WeightComponents.proof : WeightComponents.Stmt :=
  WeightComponents.proof_of
    SigmaModel.WeightSplit.proof

end SigmaModel
