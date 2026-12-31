module

public import KPZ.Statements.Sec10.Stationary
import KPZ.Proofs.Sec10.Boxes
import KPZ.Proofs.Sec10.Stationary

/-!
# `KPZ.stationaryHeightBounds`

The conditional proof `KPZ.stationaryHeightBounds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.StationaryHeightBounds.Stmt`, without hypotheses. -/
theorem KPZ.stationaryHeightBounds : KPZ.StationaryHeightBounds.Stmt :=
  KPZ.stationaryHeightBounds_of
    KPZ.periodicBoxBounds

end
