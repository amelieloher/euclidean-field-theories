module

public import SigmaModel.Statements.Gap.BisectAssembly

/-!
# GapBisect from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Gap

/-- `GapBisect` from its parts. -/
theorem GapBisect.proof_of (step : GapBisectStep.Stmt) (base : GapBaseVariance.Stmt) :
    GapBisect.Stmt :=
  gapBisect_of step base

end SigmaModel
