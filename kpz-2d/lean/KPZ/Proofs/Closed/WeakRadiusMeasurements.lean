module

public import KPZ.Statements.Sec06.Measurements
import KPZ.Proofs.Closed.ScalarMeasurementsExpansion
import KPZ.Proofs.Sec06.WeakRadius

/-!
# `KPZ.weakRadiusMeasurements`

The conditional proof `KPZ.weakRadiusMeasurements_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.WeakRadiusMeasurements.Stmt`, without hypotheses. -/
theorem KPZ.weakRadiusMeasurements : KPZ.WeakRadiusMeasurements.Stmt :=
  KPZ.weakRadiusMeasurements_of
    KPZ.scalarMeasurementsExpansion

end
