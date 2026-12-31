module

public import SigmaModel.Statements.Tilt.Assembly

/-!
# TiltLocal from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel

open SigmaModel.Tilt Filter MeasureTheory InformationTheory
open scoped Topology ENNReal

/-- `TiltLocal` from its parts. -/
theorem TiltLocal.proof_of
    (hSpin : TiltTerminalSpin.Stmt) (hRestore : TiltTerminalRestore.Stmt) :
    TiltLocal.Stmt :=
  tiltLocal_of_terminalSpin hSpin hRestore

end SigmaModel
