module

public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Closed.FoundationsStationaryKernel
import KPZ.Proofs.Closed.FoundationsValueDriftCentres
import KPZ.Proofs.Foundations.Flow.SmallStrength

/-!
# `KPZ.Foundations.stationarySmallStrength`

The conditional proof `KPZ.Foundations.stationarySmallStrength_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.StationarySmallStrength.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.stationarySmallStrength : KPZ.Foundations.StationarySmallStrength.Stmt :=
  KPZ.Foundations.stationarySmallStrength_of
    KPZ.Foundations.valueDriftCentres
    KPZ.Foundations.stationaryKernel

end
