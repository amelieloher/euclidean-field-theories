module

public import SigmaModel.Statements.Gap.StripParts

/-!
# GapCutEntropy from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Gap

/-- `GapCutEntropy` from its parts. -/
theorem GapCutEntropy.proof_of (entropy : GapStripEntropy.Stmt) (geom : GapCutFamily.Stmt) :
    GapCutEntropy.Stmt :=
  assembleGapCutEntropy entropy geom

end SigmaModel
