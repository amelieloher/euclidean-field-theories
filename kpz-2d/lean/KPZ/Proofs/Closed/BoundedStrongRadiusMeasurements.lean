module

public import KPZ.Statements.Sec10.Radii
import KPZ.Proofs.Closed.StationaryCovarianceContrast
import KPZ.Proofs.Sec10.BoundedRadii
import KPZ.Proofs.Sec10.Localisation

/-!
# `KPZ.boundedStrongRadiusMeasurements`

The conditional proof `KPZ.boundedStrongRadiusMeasurements_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.BoundedStrongRadiusMeasurements.Stmt`, without hypotheses. -/
theorem KPZ.boundedStrongRadiusMeasurements : KPZ.BoundedStrongRadiusMeasurements.Stmt :=
  KPZ.boundedStrongRadiusMeasurements_of
    KPZ.stationaryPathLocalisation
    KPZ.stationaryCovarianceContrast

end
