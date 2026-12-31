module

public import SigmaModel.Statements.Gap.OverlapTrial

/-!
# GapOverlapTrial from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Gap

/-- `GapOverlapTrial` from its parts. -/
theorem GapOverlapTrial.proof_of (strip : GapOverlapStrip.Stmt) (tails : GapOverlapTails.Stmt)
    (prod : GapMatchProduct.Stmt) (infl : GapMixedInfluence.Stmt) : GapOverlapTrial.Stmt :=
  gapOverlapTrial_of strip tails prod infl

end SigmaModel
