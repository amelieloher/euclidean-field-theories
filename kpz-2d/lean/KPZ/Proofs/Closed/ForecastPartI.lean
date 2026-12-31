module

public import KPZ.Statements.Sec09a.Forecast
import KPZ.Proofs.Closed.LocalTest
import KPZ.Proofs.Closed.RoughBounds
import KPZ.Proofs.Sec09a.ForecastOne

/-!
# `KPZ.forecast_partI`

The conditional proof `KPZ.forecast_partI_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Forecast.partI.Stmt`, without hypotheses. -/
theorem KPZ.forecast_partI : KPZ.Forecast.partI.Stmt :=
  KPZ.forecast_partI_of
    KPZ.localTest
    KPZ.roughBounds

end
