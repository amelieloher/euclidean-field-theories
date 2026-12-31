module

public import SigmaModel.Statements.Cal.ForwardLocalSteps

/-!
# CalForwardLocal from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Compact Stiff Cal

/-- `CalForwardLocal` from its parts. -/
theorem CalForwardLocal.proof_of (stage : CalForwardStage.Stmt) (compose : CalForwardCompose.Stmt) :
    CalForwardLocal.Stmt :=
  calForwardLocal_of stage compose

end SigmaModel
