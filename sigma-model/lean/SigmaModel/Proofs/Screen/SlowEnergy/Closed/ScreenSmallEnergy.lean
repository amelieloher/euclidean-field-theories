module

public import SigmaModel.Proofs.Bg.Forms.Localisation.Pair
public import SigmaModel.Proofs.FormCalc.Divergence.RotationDivergence
public import SigmaModel.Proofs.Screen.SlowEnergy.Small

/-! `ScreenSmallEnergy.Stmt`: the inputs of `ScreenSmallEnergy.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenSmallEnergy.Stmt` without open inputs. -/
theorem ScreenSmallEnergy.proof : ScreenSmallEnergy.Stmt :=
  ScreenSmallEnergy.proof_of
    SigmaModel.Bg.LocalisationPair.proof
    SigmaModel.FormCalc.RotationDivergence.proof

end SigmaModel
