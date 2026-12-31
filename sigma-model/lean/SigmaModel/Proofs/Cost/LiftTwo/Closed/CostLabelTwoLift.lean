module

public import SigmaModel.Proofs.Cost.LabelTwo.Closed.CostLabelTwoCopy
public import SigmaModel.Proofs.Cost.LiftTwo.Proof
public import SigmaModel.Proofs.Lift.Gradient.Closed.LiftGradient
public import SigmaModel.Proofs.Lift.OneSmooth.Proof

/-! `CostLabelTwoLift.Stmt`: the inputs of `CostLabelTwoLift.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostLabelTwoLift.Stmt` without open inputs. -/
theorem CostLabelTwoLift.proof : CostLabelTwoLift.Stmt :=
  CostLabelTwoLift.proof_of
    SigmaModel.CostLabelTwoCopy.proof
    SigmaModel.LiftGradient.proof
    SigmaModel.LiftOneSmooth.proof

end SigmaModel
