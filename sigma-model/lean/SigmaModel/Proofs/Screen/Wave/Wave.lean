module

public import SigmaModel.Proofs.Screen.Wave.Layer
public import SigmaModel.Statements.Screen.WaveAssembly

/-!
# `ScreenWave`
Iteration of the one-layer estimate, L5974–L5987 and L7423–L7427.
-/

public section

namespace SigmaModel

/-- The factorial estimate in both time directions. -/
theorem ScreenWave.proof_of (hloc : Bg.LocalisationPair.Stmt) : ScreenWave.Stmt :=
  screenWave_assembly (ScreenWaveLayer.proof_of hloc)

end SigmaModel
