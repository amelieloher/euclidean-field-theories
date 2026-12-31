module

public import SigmaModel.Statements.Grad.StepAssembly

/-!
# GradStepProject from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory Filter
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.Pred SigmaModel.Hist
open scoped ContDiff NNReal ENNReal Topology Matrix

/-- `GradStepProject` from its parts. -/
theorem GradStepProject.proof_of (lift : GradStepLift.Stmt) (inv : ConditionalInverse.Stmt)
    (tay : ConditionalTaylor.Stmt) (met : GradMetricEquivalence.Stmt)
    (reg : GradProjectedRegularity.Stmt) (grad : GradProjectionGradient.Stmt)
    (poin : GradResidualPoincare.Stmt) (var : GradProjectionVariance.Stmt) :
    GradStepProject.Stmt :=
  gradStepProject_of lift inv tay met reg grad poin var

end SigmaModel
