module

public import KPZ.Statements.Sec10.Contrast
import KPZ.Proofs.Closed.StationaryHeightBounds
import KPZ.Proofs.Sec10.Contrast
import KPZ.Proofs.Sec10.Futures
import KPZ.Proofs.Sec10.Localisation

/-!
# `KPZ.stationaryCovarianceContrast`

The conditional proof `KPZ.stationaryCovarianceContrast_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.StationaryCovarianceContrast.Stmt`, without hypotheses. -/
theorem KPZ.stationaryCovarianceContrast : KPZ.StationaryCovarianceContrast.Stmt :=
  KPZ.stationaryCovarianceContrast_of
    KPZ.independentFutureContrast
    KPZ.stationaryHeightBounds
    KPZ.stationaryPathLocalisation

end
