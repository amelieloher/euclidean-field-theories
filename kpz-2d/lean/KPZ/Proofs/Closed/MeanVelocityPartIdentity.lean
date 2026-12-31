module

public import KPZ.Statements.Sec05.Value
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Closed.FoundationsStationaryKernel
import KPZ.Proofs.Closed.FoundationsStationaryMoments
import KPZ.Proofs.Closed.FoundationsValueDriftCentres
import KPZ.Proofs.Sec05.Value.Velocity

/-!
# `KPZ.meanVelocity_partIdentity`

The conditional proof `KPZ.meanVelocity_partIdentity_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.MeanVelocity.partIdentity.Stmt`, without hypotheses. -/
theorem KPZ.meanVelocity_partIdentity : KPZ.MeanVelocity.partIdentity.Stmt :=
  KPZ.meanVelocity_partIdentity_of
    KPZ.Foundations.valueDriftCentres
    KPZ.Foundations.stationaryKernel
    KPZ.Foundations.stationaryInvariance
    KPZ.Foundations.stationaryMoments

end
