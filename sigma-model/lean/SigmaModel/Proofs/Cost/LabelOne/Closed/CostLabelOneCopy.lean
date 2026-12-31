module

public import SigmaModel.Proofs.Cost.LabelOne.Proof
public import SigmaModel.Proofs.Lift.History.Closed.LiftResample

/-! `CostLabelOneCopy.Stmt`: the inputs of `CostLabelOneCopy.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostLabelOneCopy.Stmt` without open inputs. -/
theorem CostLabelOneCopy.proof : CostLabelOneCopy.Stmt :=
  CostLabelOneCopy.proof_of
    SigmaModel.LiftResample.proof

end SigmaModel
