module

public import KPZ.Statements.Sec09a.Forecast
import KPZ.Proofs.Closed.BoxUpper
import KPZ.Proofs.Closed.CutDefect
import KPZ.Proofs.Closed.CutsJoinsPartBounds
import KPZ.Proofs.Closed.HighValueAtNewMax
import KPZ.Proofs.Closed.PrescribedEndsPartII
import KPZ.Proofs.Closed.SampledIntervalPartII
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Sec08.Association
import KPZ.Proofs.Sec09a.ForecastTwo

/-!
# `KPZ.forecast_partII`

The conditional proof `KPZ.forecast_partII_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Forecast.partII.Stmt`, without hypotheses. -/
theorem KPZ.forecast_partII : KPZ.Forecast.partII.Stmt :=
  KPZ.forecast_partII_of
    KPZ.sampledInterval_partII
    KPZ.prescribedEnds_partII
    KPZ.boxUpper
    KPZ.cutDefect
    KPZ.highValueAtNewMax
    KPZ.association_partCond
    KPZ.cutsJoins_partBounds
    KPZ.sampledPathTails

end
