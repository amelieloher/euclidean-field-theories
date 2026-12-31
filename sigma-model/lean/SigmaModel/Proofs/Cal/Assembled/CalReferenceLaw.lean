module

public import SigmaModel.Statements.Cal.ReferenceSteps

/-!
# CalReferenceLaw from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Compact Stiff Cal

/-- `CalReferenceLaw` from its parts. -/
theorem CalReferenceLaw.proof_of (draws : CalReferenceDraws.Stmt) (spine : CalReferenceSpine.Stmt) :
    CalReferenceLaw.Stmt :=
  calReferenceLaw_of draws spine

end SigmaModel
