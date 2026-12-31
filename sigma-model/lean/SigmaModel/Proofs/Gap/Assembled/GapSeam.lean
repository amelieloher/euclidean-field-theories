module

public import SigmaModel.Statements.Gap.SeamParts

/-!
# GapSeam from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Gap Stiff Compact

/-- `GapSeam` from its parts. -/
theorem GapSeam.proof_of (inc : GapSeamIncrement.Stmt) (osc : GapSquareOscillation.Stmt)
    (count : GapSeamCount.Stmt) : GapSeam.Stmt :=
  assembleGapSeam inc osc count

end SigmaModel
