module

public import SigmaModel.Proofs.Cost.LabelOne.Closed.CostLabelOneCopy
public import SigmaModel.Proofs.Cost.LiftOne.Proof
public import SigmaModel.Proofs.Lift.Gradient.Closed.LiftGradient
public import SigmaModel.Proofs.Lift.OneSmooth.Proof

/-! `CostLabelOneLift.Stmt`: the inputs of `CostLabelOneLift.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostLabelOneLift.Stmt` without open inputs. -/
theorem CostLabelOneLift.proof : CostLabelOneLift.Stmt :=
  CostLabelOneLift.proof_of
    SigmaModel.CostLabelOneCopy.proof
    SigmaModel.LiftGradient.proof
    SigmaModel.LiftOneSmooth.proof

end SigmaModel
