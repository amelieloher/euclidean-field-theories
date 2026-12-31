module

public import SigmaModel.Statements.Tilt.GrowthAssembly

/-!
# TiltGrowth from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel.Tilt.GrowthAsm

open MeasureTheory ProbabilityTheory SigmaModel.Tilt SigmaModel.Compact SigmaModel.Stiff
open scoped ENNReal

/-- `TiltGrowth` from its parts. -/
theorem _root_.SigmaModel.TiltGrowth.proof_of (h1 : TiltGrowthStep.Stmt)
    (h2 : TiltReciprocalSum.Stmt)
    (h3 : CalReverseStepSupport.Stmt) : TiltGrowth.Stmt :=
  _root_.SigmaModel.tiltGrowth_of_step h1 h2 h3

end SigmaModel.Tilt.GrowthAsm
