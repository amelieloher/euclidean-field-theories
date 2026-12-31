module

public import KPZ.Statements.Sec10.TheoremAiii
import KPZ.Proofs.Closed.BoundedStrongRadiusMeasurements
import KPZ.Proofs.Closed.LargeStrongRadiusMeasurements
import KPZ.Proofs.Closed.WeakRadiusMeasurements
import KPZ.Proofs.Sec10.TheoremAiii

/-!
# `KPZ.strongCouplingMeasurements`

The conditional proof `KPZ.strongCouplingMeasurements_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.StrongCouplingMeasurements.Stmt`, without hypotheses. -/
theorem KPZ.strongCouplingMeasurements : KPZ.StrongCouplingMeasurements.Stmt :=
  KPZ.strongCouplingMeasurements_of
    KPZ.weakRadiusMeasurements
    KPZ.largeStrongRadiusMeasurements
    KPZ.boundedStrongRadiusMeasurements

end
