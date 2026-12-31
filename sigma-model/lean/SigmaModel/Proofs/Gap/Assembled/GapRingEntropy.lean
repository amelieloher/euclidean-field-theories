module

public import SigmaModel.Statements.Gap.StripParts

/-!
# GapRingEntropy from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Gap

/-- `GapRingEntropy` from its parts. -/
theorem GapRingEntropy.proof_of (entropy : GapStripEntropy.Stmt) (geom : GapRingFamily.Stmt) :
    GapRingEntropy.Stmt :=
  assembleGapRingEntropy entropy geom

end SigmaModel
