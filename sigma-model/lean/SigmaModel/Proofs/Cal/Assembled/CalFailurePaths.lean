module

public import SigmaModel.Statements.Cal.SimulatorSteps

/-!
# CalFailurePaths from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Compact Hist

/-- `CalFailurePaths` from its parts. -/
theorem CalFailurePaths.proof_of (sim : CalSimulator.Stmt) (spread : CalSpread.Stmt)
    (bound : CalPathBound.Stmt) : CalFailurePaths.Stmt :=
  calFailurePaths_of sim spread bound

end SigmaModel
