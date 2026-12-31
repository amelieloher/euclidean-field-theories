module

public import SigmaModel.Proofs.Bg.Forms.Localisation.Pair
public import SigmaModel.Proofs.Screen.SlowEnergy.Slow

/-! `ScreenSlowEnergy.Stmt`: the inputs of `ScreenSlowEnergy.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenSlowEnergy.Stmt` without open inputs. -/
theorem ScreenSlowEnergy.proof : ScreenSlowEnergy.Stmt :=
  ScreenSlowEnergy.proof_of
    SigmaModel.Bg.LocalisationPair.proof

end SigmaModel
