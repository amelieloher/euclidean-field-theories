module

public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowLaw
import KPZ.Proofs.Closed.FoundationsFlowSmoothing
import KPZ.Proofs.Foundations.Flow.Pullback

/-!
# `KPZ.Foundations.stationaryPullback`

The conditional proof `KPZ.Foundations.stationaryPullback_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.StationaryPullback.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.stationaryPullback : KPZ.Foundations.StationaryPullback.Stmt :=
  KPZ.Foundations.stationaryPullback_of
    KPZ.Foundations.flowBasic
    KPZ.Foundations.flowSmoothing
    KPZ.Foundations.flowLaw

end
