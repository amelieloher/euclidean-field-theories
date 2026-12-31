module

public import SigmaModel.Proofs.Compact.GridFacts.Partition
public import SigmaModel.Proofs.Grad.Assembled.Closed.GradRegularLift
public import SigmaModel.Proofs.Grad.Assembled.GradStepLift
public import SigmaModel.Proofs.Grad.CompactLift.Limit
public import SigmaModel.Proofs.Grad.FrameRule.FrameRule
public import SigmaModel.Proofs.Grad.VelocityCost.Closed.GradVelocityCost
public import SigmaModel.Proofs.Stiff.Inverse.Proof
public import SigmaModel.Proofs.Stiff.Taylor.Proof

/-! `GradStepLift.Stmt`: the inputs of `GradStepLift.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradStepLift.Stmt` without open inputs. -/
theorem GradStepLift.proof : GradStepLift.Stmt :=
  GradStepLift.proof_of
    SigmaModel.ConditionalInverse.proof
    SigmaModel.GradFrameRule.proof
    SigmaModel.ConditionalTaylor.proof
    SigmaModel.CompactGridPartition.proof
    SigmaModel.GradRegularLift.proof
    SigmaModel.GradCompactLift.proof
    SigmaModel.GradVelocityCost.proof

end SigmaModel
