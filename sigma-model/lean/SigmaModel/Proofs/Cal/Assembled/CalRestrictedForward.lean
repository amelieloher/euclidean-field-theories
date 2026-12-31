module

public import SigmaModel.Statements.Cal.ForwardSteps

/-!
# CalRestrictedForward from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open Compact Stiff Cal Hist

/-- `CalRestrictedForward` from its parts. -/
theorem CalRestrictedForward.proof_of (coupling : CalRestrictedCoupling.Stmt)
    (lip : CalRestrictedLipschitz.Stmt) : CalRestrictedForward.Stmt :=
  calRestrictedForward_of coupling lip

end SigmaModel
