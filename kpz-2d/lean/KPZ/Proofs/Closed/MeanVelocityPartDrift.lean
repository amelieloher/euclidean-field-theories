module

public import KPZ.Statements.Sec05.Value
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Closed.FoundationsStationaryKernel
import KPZ.Proofs.Closed.FoundationsStationaryMoments
import KPZ.Proofs.Closed.FoundationsValueDriftCentres
import KPZ.Proofs.Sec05.Value.Velocity

/-!
# `KPZ.meanVelocity_partDrift`

The conditional proof `KPZ.meanVelocity_partDrift_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.MeanVelocity.partDrift.Stmt`, without hypotheses. -/
theorem KPZ.meanVelocity_partDrift : KPZ.MeanVelocity.partDrift.Stmt :=
  KPZ.meanVelocity_partDrift_of
    KPZ.Foundations.valueDriftCentres
    KPZ.Foundations.stationaryKernel
    KPZ.Foundations.stationaryInvariance
    KPZ.Foundations.stationaryMoments

end
