module

public import SigmaModel.Statements.Tilt.TerminalAssembly

/-!
# TiltTerminalSpin from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel.Tilt.TerminalAsm

open MeasureTheory ProbabilityTheory InformationTheory Filter SigmaModel.Tilt SigmaModel.Compact
open SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal Topology

/-- `TiltTerminalSpin` from its parts. -/
theorem _root_.SigmaModel.TiltTerminalSpin.proof_of
    (hSpin : TiltSpinRecovery.Stmt) (hChord : CalEntropyChordTransfer.Stmt)
    (hTV : CalEntropyTransfer.Stmt.{0,0}) (hTower : TiltWindowTower.Stmt)
    (hSamp : CalSamplingLaw.Stmt) : TiltTerminalSpin.Stmt :=
  _root_.SigmaModel.tiltTerminalSpin_of_recovery hSpin hChord hTV hTower hSamp

end SigmaModel.Tilt.TerminalAsm
