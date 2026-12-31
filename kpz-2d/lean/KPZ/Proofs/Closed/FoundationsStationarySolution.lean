module

public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Closed.FoundationsFlowSmoothing
import KPZ.Proofs.Closed.FoundationsFlowSolvesPartExistence
import KPZ.Proofs.Closed.FoundationsStationaryPullback
import KPZ.Proofs.Foundations.Flow.Uniqueness
import KPZ.Proofs.Foundations.Flow.WholeLine

/-!
# `KPZ.Foundations.stationarySolution`

The conditional proof `KPZ.Foundations.stationarySolution_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.StationarySolution.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.stationarySolution : KPZ.Foundations.StationarySolution.Stmt :=
  KPZ.Foundations.stationarySolution_of
    KPZ.Foundations.stationaryPullback
    KPZ.Foundations.flowSolves_partExistence
    KPZ.Foundations.flowSolves_partUniqueness
    KPZ.Foundations.flowSmoothing

end
