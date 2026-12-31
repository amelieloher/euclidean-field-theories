module

public import SigmaModel.Statements.Gap.BisectParts

/-!
# GapBisectStep from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Gap

/-- `GapBisectStep` from its parts. -/
theorem GapBisectStep.proof_of (overlap : GapOverlap.Stmt) (split : GapSplitVariance.Stmt)
    (tower : GapSiteTower.Stmt) (place : GapPlacements.Stmt) : GapBisectStep.Stmt :=
  gapBisectStep_of overlap split tower place

end SigmaModel
