module

public import SigmaModel.Statements.Cal.SimulatorSteps

/-!
# CalFailureMany from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Compact Hist

/-- `CalFailureMany` from its parts. -/
theorem CalFailureMany.proof_of (sim : CalSimulator.Stmt) (spread : CalSpread.Stmt)
    (bound : CalManyBound.Stmt) : CalFailureMany.Stmt :=
  calFailureMany_of sim spread bound

end SigmaModel
