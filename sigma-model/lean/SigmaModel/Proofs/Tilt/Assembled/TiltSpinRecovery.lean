module

public import SigmaModel.Statements.Tilt.Assembly

/-!
# TiltSpinRecovery from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open SigmaModel.Tilt Filter MeasureTheory InformationTheory
open scoped Topology ENNReal

/-- `TiltSpinRecovery` from its parts. -/
theorem TiltSpinRecovery.proof_of (hPath : TiltPathBound.Stmt) :
    TiltSpinRecovery.Stmt :=
  tiltSpinRecovery_of_pathBound hPath

end SigmaModel
