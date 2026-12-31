module

public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Closed.FoundationsFlowLaw
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Closed.FoundationsStationaryLaw
import KPZ.Proofs.Foundations.Flow.Stationary.Invariance

/-!
# `KPZ.Foundations.stationaryInvariance`

The conditional proof `KPZ.Foundations.stationaryInvariance_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.StationaryInvariance.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.stationaryInvariance : KPZ.Foundations.StationaryInvariance.Stmt :=
  KPZ.Foundations.stationaryInvariance_of
    KPZ.Foundations.stationaryLaw
    KPZ.Foundations.flowTransform
    KPZ.Foundations.flowLaw

end
