module

public import SigmaModel.Statements.Cal.SmoothingSteps

/-!
# CalCancelSmoothing from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff
open Compact Stiff Cal

/-- `CalCancelSmoothing` from its parts. -/
theorem CalCancelSmoothing.proof_of (rec : CalCancelRecursion.Stmt)
    (loc : CalCancelLocalisation.Stmt) (der : CalCancelFirstDerivative.Stmt) :
    CalCancelSmoothing.Stmt :=
  calCancelSmoothing_of rec loc der

end SigmaModel
