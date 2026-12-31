module

public import SigmaModel.Statements.Grad.StepAssembly

/-!
# GradStepLift from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory Filter
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.Pred SigmaModel.Hist
open scoped ContDiff NNReal ENNReal Topology Matrix

/-- `GradStepLift` from its parts. -/
theorem GradStepLift.proof_of (inv : ConditionalInverse.Stmt) (fr : GradFrameRule.Stmt)
    (tay : ConditionalTaylor.Stmt) (part : CompactGridPartition.Stmt)
    (rl : GradRegularLift.Stmt) (cl : GradCompactLift.Stmt) (vc : GradVelocityCost.Stmt) :
    GradStepLift.Stmt :=
  gradStepLift_of inv fr tay part rl cl vc

end SigmaModel
