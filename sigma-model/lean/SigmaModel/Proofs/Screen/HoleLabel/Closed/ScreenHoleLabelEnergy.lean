module

public import SigmaModel.Proofs.Bg.Forms.CostSmooth.Proof
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Measurable
public import SigmaModel.Proofs.FormCalc.Cost.Box
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import SigmaModel.Proofs.FormCalc.Subdivision.CostSubWeighted
public import SigmaModel.Proofs.FormCalc.Subdivision.SpeedScale
public import SigmaModel.Proofs.Screen.BallEnergy.Closed.ScreenBallEnergy
public import SigmaModel.Proofs.Screen.CommTwo.Retained
public import SigmaModel.Proofs.Screen.HoleLabel.Proof
public import SigmaModel.Proofs.Screen.SlowEnergy.Closed.ScreenSlowEnergy
public import SigmaModel.Proofs.Screen.SlowEnergy.Closed.ScreenSmallEnergy

/-! `ScreenHoleLabelEnergy.Stmt`: the inputs of `ScreenHoleLabelEnergy.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenHoleLabelEnergy.Stmt` without open inputs. -/
theorem ScreenHoleLabelEnergy.proof : ScreenHoleLabelEnergy.Stmt :=
  ScreenHoleLabelEnergy.proof_of
    SigmaModel.Bg.CostSmooth.proof
    SigmaModel.ScreenRetainedBox.proof
    SigmaModel.ScreenBallEnergy.proof
    SigmaModel.ScreenSlowEnergy.proof
    SigmaModel.ScreenSmallEnergy.proof
    SigmaModel.FormCalc.CostSubWeighted.proof
    SigmaModel.FormCalc.SpeedScale.proof
    SigmaModel.FormCalc.BoxCost.proof
    SigmaModel.FormCalc.TraceRatioBounds.proof
    SigmaModel.Bg.FibreLabelsMeasurable.proof

end SigmaModel
