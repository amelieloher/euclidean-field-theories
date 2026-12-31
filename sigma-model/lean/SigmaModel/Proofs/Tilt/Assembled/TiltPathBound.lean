module

public import SigmaModel.Statements.Tilt.PathAssembly

/-!
# TiltPathBound from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel.Tilt.PathAsm

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff
open SigmaModel.Tilt SigmaModel.Cal
open scoped ENNReal

/-- `TiltPathBound` from its parts. -/
theorem _root_.SigmaModel.TiltPathBound.proof_of
    (hReplay : TiltReplay.Stmt) (hInt : TiltIntermediate.Stmt) (hCouple : TiltPathCouple.Stmt)
    (hMarg : TiltDescentMarginal.Stmt) (hLarge : TiltLargeComponents.Stmt)
    (hSum : TiltPathSum.Stmt) (hWin : TiltAnchorWindows.Stmt)
    (hJoint : CalEntropyJoint.Stmt) (hTilt : CalTiltProjection.Stmt)
    (hMax : Bg.MaximalCoupling.Stmt.{0,0}) (hGlue : Bg.CouplingGlue.Stmt.{0,0,0}) :
    TiltPathBound.Stmt :=
  _root_.SigmaModel.tiltPathBound_of_parts hReplay hInt hCouple hMarg hLarge hSum hWin hJoint hTilt hMax hGlue

end SigmaModel.Tilt.PathAsm
