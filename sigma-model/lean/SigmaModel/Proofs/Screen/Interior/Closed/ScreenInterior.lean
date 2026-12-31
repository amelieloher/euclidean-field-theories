module

public import SigmaModel.Proofs.Bg.Forms.FibreFields.Measurable
public import SigmaModel.Proofs.Bg.Forms.Localisation.Pair
public import SigmaModel.Proofs.Screen.Amplitude.Closed.ScreenAmplitude
public import SigmaModel.Proofs.Screen.Interior.Interior

/-! `ScreenInterior.Stmt`: the inputs of `ScreenInterior.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenInterior.Stmt` without open inputs. -/
theorem ScreenInterior.proof : ScreenInterior.Stmt :=
  ScreenInterior.proof_of
    SigmaModel.ScreenAmplitude.proof
    SigmaModel.Bg.LocalisationPair.proof
    SigmaModel.Bg.FibreMeasurable.proof
    SigmaModel.Bg.FibreLabelsMeasurable.proof

end SigmaModel
