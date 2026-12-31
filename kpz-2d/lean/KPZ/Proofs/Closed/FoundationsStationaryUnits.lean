module

public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Closed.FoundationsFlowLaw
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Foundations.Flow.Stationary.Units

/-!
# `KPZ.Foundations.stationaryUnits`

The conditional proof `KPZ.Foundations.stationaryUnits_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.StationaryUnits.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.stationaryUnits : KPZ.Foundations.StationaryUnits.Stmt :=
  KPZ.Foundations.stationaryUnits_of
    KPZ.Foundations.flowTransform
    KPZ.Foundations.flowLaw

end
