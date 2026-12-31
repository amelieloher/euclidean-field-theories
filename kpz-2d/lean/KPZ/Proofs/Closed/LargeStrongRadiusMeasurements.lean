module

public import KPZ.Statements.Sec10.Radii
import KPZ.Proofs.Closed.MaximiserMeanSpread
import KPZ.Proofs.Closed.StationaryCovarianceContrast
import KPZ.Proofs.Sec10.LargeRadii
import KPZ.Proofs.Sec10.Localisation

/-!
# `KPZ.largeStrongRadiusMeasurements`

The conditional proof `KPZ.largeStrongRadiusMeasurements_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.LargeStrongRadiusMeasurements.Stmt`, without hypotheses. -/
theorem KPZ.largeStrongRadiusMeasurements : KPZ.LargeStrongRadiusMeasurements.Stmt :=
  KPZ.largeStrongRadiusMeasurements_of
    KPZ.stationaryPathLocalisation
    KPZ.maximiserMeanSpread
    KPZ.stationaryCovarianceContrast

end
