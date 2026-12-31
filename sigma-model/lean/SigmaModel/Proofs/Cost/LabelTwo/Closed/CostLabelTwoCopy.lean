module

public import SigmaModel.Proofs.Cost.ExteriorTwo.Closed.CostTwoExterior
public import SigmaModel.Proofs.Cost.LabelTwo.Proof
public import SigmaModel.Proofs.Lift.History.Closed.LiftResample

/-! `CostLabelTwoCopy.Stmt`: the inputs of `CostLabelTwoCopy.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostLabelTwoCopy.Stmt` without open inputs. -/
theorem CostLabelTwoCopy.proof : CostLabelTwoCopy.Stmt :=
  CostLabelTwoCopy.proof_of
    SigmaModel.CostTwoExterior.proof
    SigmaModel.LiftResample.proof

end SigmaModel
