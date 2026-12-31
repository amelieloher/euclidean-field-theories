module

public import SigmaModel.Statements.Cal.Assembly

/-!
# CalEntropyPinsker from the statements of its parts

The assembly stands beside the statements.
-/

public section

universe u
namespace SigmaModel

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal
open Compact Stiff Cal

/-- `CalEntropyPinsker` from its parts. -/
theorem CalEntropyPinsker.proof_of (forward : CalEntropyForward.Stmt.{u})
    (reverse : CalEntropyReverse.Stmt.{u}) : CalEntropyPinsker.Stmt.{u} :=
  calEntropyPinsker_of forward reverse

end SigmaModel
