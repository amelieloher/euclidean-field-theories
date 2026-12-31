module

public import SigmaModel.Statements.Cal.ReverseSteps

/-!
# CalEntropyReverse from the statements of its parts

The assembly stands beside the statements.
-/

public section

universe u
namespace SigmaModel

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open Compact Stiff Cal

/-- `CalEntropyReverse` from its parts. -/
theorem CalEntropyReverse.proof_of (sampling : CalSamplingLaw.Stmt) (mgf : CalReverseMGF.Stmt)
    (pin : CalMGFPinsker.Stmt.{u}) : CalEntropyReverse.Stmt.{u} :=
  calEntropyReverse_of sampling mgf pin

end SigmaModel
