module

public import SigmaModel.Proofs.Stiff.Assembled.Closed.GridIncrement
public import SigmaModel.Proofs.Stiff.Assembled.Closed.RegularEnergy
public import SigmaModel.Proofs.Stiff.Assembled.CompactClockConstruction
public import SigmaModel.Proofs.Stiff.ChainEnd.Proof
public import SigmaModel.Proofs.Stiff.ChainStart.Proof
public import SigmaModel.Proofs.Stiff.ChainStep.Proof
public import SigmaModel.Proofs.Stiff.ClockCentres.Closed.ClockCentres
public import SigmaModel.Proofs.Stiff.ClockConditional.Proof
public import SigmaModel.Proofs.Stiff.ClockEndFamilies.Closed.ClockEndFamilies
public import SigmaModel.Proofs.Stiff.ClockEnds.Proof
public import SigmaModel.Proofs.Stiff.ClockFamilies.Closed.ClockFamilies
public import SigmaModel.Proofs.Stiff.ClockFirstHistory.Proof
public import SigmaModel.Proofs.Stiff.ClockFirstLevel.Proof
public import SigmaModel.Proofs.Stiff.ClockFirsts.Proof
public import SigmaModel.Proofs.Stiff.ClockHistories.Proof
public import SigmaModel.Proofs.Stiff.ClockLocalTests.Main
public import SigmaModel.Proofs.Stiff.ClockPasses.Main
public import SigmaModel.Proofs.Stiff.ClockRatios.Proof
public import SigmaModel.Proofs.Stiff.ClockStrips.Closed
public import SigmaModel.Proofs.Stiff.ClockSystems.Proof
public import SigmaModel.Proofs.Stiff.ClockTrajectory.Proof
public import SigmaModel.Proofs.Stiff.Prediction.Proof
public import SigmaModel.Proofs.Stiff.ScheduleGeometry.Proof

/-! `CompactClockConstruction.Stmt`: the inputs of `CompactClockConstruction.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactClockConstruction.Stmt` without open inputs. -/
theorem CompactClockConstruction.proof : CompactClockConstruction.Stmt :=
  CompactClockConstruction.proof_of
    SigmaModel.ClockTrajectory.proof
    SigmaModel.UniformPrediction.proof
    SigmaModel.RegularEnergy.proof
    SigmaModel.GridIncrement.proof
    SigmaModel.ClockCentres.proof
    SigmaModel.ClockRatios.proof
    SigmaModel.ClockStrips.proof
    SigmaModel.ClockLocalTests.proof
    SigmaModel.ClockPasses.proof
    SigmaModel.ClockFamilies.proof
    SigmaModel.ClockSystems.proof
    SigmaModel.ClockConditional.proof
    SigmaModel.ClockHistories.proof
    SigmaModel.ClockFirsts.proof
    SigmaModel.ClockFirstHistory.proof
    SigmaModel.ClockFirstLevel.proof
    SigmaModel.ClockEndFamilies.proof
    SigmaModel.ClockEnds.proof
    SigmaModel.ScheduleGeometry.proof
    SigmaModel.ChainStart.proof
    SigmaModel.ChainStep.proof
    SigmaModel.ChainEnd.proof

end SigmaModel
