module

public import SigmaModel.Statements.Screen.Assembly
public import SigmaModel.Proofs.Screen.Decay.AtGrid
public import SigmaModel.Proofs.Screen.Connection.Spacing
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure
public import SigmaModel.Proofs.Stable.Positivity.TorusLaw
public import SigmaModel.Proofs.Stable.Positivity.Correlation

/-!
# ScreenDecay
L6123–L6129, L6131–L6191. Assemble the entry, bad-vertex, grid-decay
and positivity estimates using the assembly.
-/

public section

namespace SigmaModel

theorem ScreenDecay.proof_of (hentry : ScreenEntry.Stmt)
    (hbad : ScreenBadProbability.Stmt) : ScreenDecay.Stmt :=
  screenDecay_assembly hentry LocPressureExists.proof ScreenSpacingThreshold.proof hbad
    ScreenDecayAtGrid.proof RotorTorusLaw.proof RotorCorrelationNonnegative.proof

end SigmaModel
