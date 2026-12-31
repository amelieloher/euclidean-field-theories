module

public import SigmaModel.Statements.Gap.OpeningParts

/-!
# GapOpeningCoupling from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Gap

/-- `GapOpeningCoupling` from its parts. -/
theorem GapOpeningCoupling.proof_of (walls : GapWallSeparation.Stmt)
    (tails : GapOpeningTails.Stmt) (scalar : GapOpeningScalar.Stmt) (cut : GapCutEntropy.Stmt)
    (mass : GapEntropyMatch.Stmt) (prod : GapMatchProduct.Stmt) (infl : GapMixedInfluence.Stmt)
    (recur : GapTrialRecursion.Stmt) : GapOpeningCoupling.Stmt :=
  assembleGapOpeningCoupling walls tails scalar cut mass prod infl recur

end SigmaModel
