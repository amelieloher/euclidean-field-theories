module

public import KPZ.Statements.Sec09a.Levels
import KPZ.Proofs.Closed.Concentration
import KPZ.Proofs.Closed.DeficitBounds
import KPZ.Proofs.Closed.ForecastPartI
import KPZ.Proofs.Closed.ForecastPartII
import KPZ.Proofs.Closed.HighValueAtNewMax
import KPZ.Proofs.Closed.LevelDisplacement
import KPZ.Proofs.Closed.LocalTest
import KPZ.Proofs.Closed.RoughBounds
import KPZ.Proofs.Closed.SampledIntervalPartII
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Sec09a.LongFlat

/-!
# `KPZ.longFlatRanges`

The conditional proof `KPZ.longFlatRanges_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.LongFlatRanges.Stmt`, without hypotheses. -/
theorem KPZ.longFlatRanges : KPZ.LongFlatRanges.Stmt :=
  KPZ.longFlatRanges_of
    KPZ.localTest
    KPZ.concentration
    KPZ.forecast_partI
    KPZ.forecast_partII
    KPZ.deficit_bounds
    KPZ.highValueAtNewMax
    KPZ.sampledInterval_partII
    KPZ.levelDisplacement
    KPZ.roughBounds
    KPZ.sampledPathTails

end
