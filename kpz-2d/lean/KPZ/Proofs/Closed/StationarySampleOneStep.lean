module

public import KPZ.Statements.Sec06.TrialOperators
import KPZ.Proofs.Closed.OneInterval
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Foundations.TorusMeasures.StationaryMarginals
import KPZ.Proofs.Sec06.OneStep

/-!
# `KPZ.stationarySampleOneStep`

The conditional proof `KPZ.stationarySampleOneStep_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.StationarySampleOneStep.Stmt`, without hypotheses. -/
theorem KPZ.stationarySampleOneStep : KPZ.StationarySampleOneStep.Stmt :=
  KPZ.stationarySampleOneStep_of
    KPZ.oneInterval
    KPZ.Foundations.stationarySampleMarginals
    KPZ.Foundations.projectedPositionVariation

end
