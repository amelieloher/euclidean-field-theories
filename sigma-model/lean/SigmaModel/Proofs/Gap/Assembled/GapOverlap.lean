module

public import SigmaModel.Statements.Gap.OverlapParts

/-!
# GapOverlap from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Gap

/-- `GapOverlap` from its parts. -/
theorem GapOverlap.proof_of (trial : GapOverlapTrial.Stmt) (recur : GapTrialRecursion.Stmt)
    (ends : GapAheadEnds.Stmt) : GapOverlap.Stmt :=
  assembleGapOverlap trial recur ends

end SigmaModel
