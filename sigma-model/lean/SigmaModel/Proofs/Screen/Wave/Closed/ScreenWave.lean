module

public import SigmaModel.Proofs.Bg.Forms.Localisation.Pair
public import SigmaModel.Proofs.Screen.Wave.Wave

/-! `ScreenWave.Stmt`: the inputs of `ScreenWave.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenWave.Stmt` without open inputs. -/
theorem ScreenWave.proof : ScreenWave.Stmt :=
  ScreenWave.proof_of
    SigmaModel.Bg.LocalisationPair.proof

end SigmaModel
