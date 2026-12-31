module

public import SigmaModel.Proofs.FormCalc.Subdivision.CostSub
public import SigmaModel.Proofs.Screen.Amplitude.Amplitude

/-! `ScreenAmplitude.Stmt`: the inputs of `ScreenAmplitude.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenAmplitude.Stmt` without open inputs. -/
theorem ScreenAmplitude.proof : ScreenAmplitude.Stmt :=
  ScreenAmplitude.proof_of
    SigmaModel.FormCalc.CostSub.proof

end SigmaModel
