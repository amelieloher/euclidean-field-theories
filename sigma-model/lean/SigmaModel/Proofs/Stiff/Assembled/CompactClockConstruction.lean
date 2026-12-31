module

public import SigmaModel.Proofs.Stiff.ClockAssembly.Main

/-! The construction of the clock (P2:L2960–3085) from its parts. -/

public section

namespace SigmaModel

theorem CompactClockConstruction.proof_of
    (hTraj : ClockTrajectory.Stmt)
    (hPred : UniformPrediction.Stmt)
    (hReg : RegularEnergy.Stmt)
    (hInc : GridIncrement.Stmt)
    (hCen : ClockCentres.Stmt)
    (hRat : ClockRatios.Stmt)
    (hStr : ClockStrips.Stmt)
    (h1 : ClockLocalTests.Stmt)
    (h2 : ClockPasses.Stmt)
    (h3 : ClockFamilies.Stmt)
    (hSys : ClockSystems.Stmt)
    (hCon : ClockConditional.Stmt)
    (hHis : ClockHistories.Stmt)
    (h4 : ClockFirsts.Stmt)
    (hFH : ClockFirstHistory.Stmt)
    (hFL : ClockFirstLevel.Stmt)
    (h5 : ClockEndFamilies.Stmt)
    (hEnd : ClockEnds.Stmt)
    (hG : ScheduleGeometry.Stmt)
    (hA : ChainStart.Stmt)
    (hB : ChainStep.Stmt)
    (hE : ChainEnd.Stmt) :
    CompactClockConstruction.Stmt :=
  ClockSupply.compactClockConstruction_of hTraj hPred hReg hInc hCen hRat hStr h1 h2 h3 hSys hCon hHis h4 hFH hFL h5 hEnd hG hA hB hE

end SigmaModel
