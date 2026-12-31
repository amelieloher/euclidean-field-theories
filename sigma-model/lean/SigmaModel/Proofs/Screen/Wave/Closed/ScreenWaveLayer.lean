module

public import SigmaModel.Proofs.Bg.Forms.Localisation.Pair
public import SigmaModel.Proofs.Screen.Wave.Layer

/-! `ScreenWaveLayer.Stmt`: the inputs of `ScreenWaveLayer.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenWaveLayer.Stmt` without open inputs. -/
theorem ScreenWaveLayer.proof : ScreenWaveLayer.Stmt :=
  ScreenWaveLayer.proof_of
    SigmaModel.Bg.LocalisationPair.proof

end SigmaModel
