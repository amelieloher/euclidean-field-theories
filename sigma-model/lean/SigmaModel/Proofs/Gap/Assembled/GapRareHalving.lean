module

public import SigmaModel.Statements.Gap.RareParts

/-!
# GapRareHalving from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Gap

/-- `GapRareHalving` from its parts. -/
theorem GapRareHalving.proof_of (factor : GapPairFactor.Stmt) (fail : GapPairsFail.Stmt)
    (step : GapRareStep.Stmt) : GapRareHalving.Stmt :=
  assembleGapRareHalving factor fail step

end SigmaModel
