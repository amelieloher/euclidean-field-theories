module

public import SigmaModel.Statements.Gap.PathParts

/-!
# GapTerminalPathEstimate from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff
open Gap Compact Hist Grad Stiff Del

/-- `GapTerminalPathEstimate` from its parts. -/
theorem GapTerminalPathEstimate.proof_of (law : GapTerminalPathLaw.Stmt)
    (int : GapPathIntegral.Stmt) : GapTerminalPathEstimate.Stmt :=
  assembleGapTerminalPathEstimate law int

end SigmaModel
