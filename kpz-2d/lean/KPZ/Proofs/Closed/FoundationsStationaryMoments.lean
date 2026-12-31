module

public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Closed.FoundationsFlowSmoothing
import KPZ.Proofs.Foundations.Flow.Stationary.Moments

/-!
# `KPZ.Foundations.stationaryMoments`

The conditional proof `KPZ.Foundations.stationaryMoments_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.StationaryMoments.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.stationaryMoments : KPZ.Foundations.StationaryMoments.Stmt :=
  KPZ.Foundations.stationaryMoments_of
    KPZ.Foundations.flowSmoothing

end
