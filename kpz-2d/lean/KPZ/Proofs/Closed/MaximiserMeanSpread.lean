module

public import KPZ.Statements.Sec10.Contrast
import KPZ.Proofs.Closed.StationaryHeightBounds
import KPZ.Proofs.Sec10.Futures
import KPZ.Proofs.Sec10.Localisation
import KPZ.Proofs.Sec10.Spread

/-!
# `KPZ.maximiserMeanSpread`

The conditional proof `KPZ.maximiserMeanSpread_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.MaximiserMeanSpread.Stmt`, without hypotheses. -/
theorem KPZ.maximiserMeanSpread : KPZ.MaximiserMeanSpread.Stmt :=
  KPZ.maximiserMeanSpread_of
    KPZ.independentFutureContrast
    KPZ.stationaryHeightBounds
    KPZ.stationaryPathLocalisation

end
