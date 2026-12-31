module

public import SigmaModel.Proofs.Bg.Forms.FibreFields.Measurable
public import SigmaModel.Proofs.FormCalc.Divergence.SitePairBounds
public import SigmaModel.Proofs.Screen.BallEnergy.Proof
public import SigmaModel.Proofs.Screen.LocalTail.Closed.ScreenLocalTail

/-! `ScreenBallEnergy.Stmt`: the inputs of `ScreenBallEnergy.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenBallEnergy.Stmt` without open inputs. -/
theorem ScreenBallEnergy.proof : ScreenBallEnergy.Stmt :=
  ScreenBallEnergy.proof_of
    SigmaModel.ScreenLocalTail.proof
    SigmaModel.Bg.FibreLabelsMeasurable.proof
    SigmaModel.FormCalc.SitePairBounds.proof

end SigmaModel
