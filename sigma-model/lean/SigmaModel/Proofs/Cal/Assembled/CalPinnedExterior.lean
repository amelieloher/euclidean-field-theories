module

public import SigmaModel.Statements.Cal.PinnedSteps

/-!
# CalPinnedExterior from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Compact Stiff Cal

/-- `CalPinnedExterior` from its parts. -/
theorem CalPinnedExterior.proof_of (one : CalPinnedOneSite.Stmt)
    (sum : CalPinnedBoundarySum.Stmt) : CalPinnedExterior.Stmt :=
  calPinnedExterior_of one sum

end SigmaModel
