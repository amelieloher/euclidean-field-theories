module

public import KPZ.Statements.Sec05.Energy
import KPZ.Proofs.Closed.DesignatedPairsHolds
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Closed.FoundationsStationaryKernel
import KPZ.Proofs.Closed.StoppedEnergy
import KPZ.Proofs.Sec05.Energy

/-!
# `KPZ.maximiserEnergy`

The conditional proof `KPZ.maximiserEnergy_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.MaximiserEnergy.Stmt`, without hypotheses. -/
theorem KPZ.maximiserEnergy : KPZ.MaximiserEnergy.Stmt :=
  KPZ.maximiserEnergy_of
    KPZ.designatedPairs_holds
    KPZ.stoppedEnergy
    KPZ.Foundations.stationaryKernel
    KPZ.Foundations.stationaryInvariance

end
