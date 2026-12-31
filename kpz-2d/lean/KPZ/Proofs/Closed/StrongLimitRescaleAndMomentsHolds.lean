module

public import KPZ.Statements.Sec11.Units
import KPZ.Proofs.Closed.StationaryHeightBounds
import KPZ.Proofs.Sec10.Boxes
import KPZ.Proofs.Sec10.HighValues
import KPZ.Proofs.Sec11.Units

/-!
# `KPZ.strong_limit_rescale_and_moments_holds`

The conditional proof `KPZ.strong_limit_rescale_and_moments_holds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.strong_limit_rescale_and_moments.Stmt`, without hypotheses. -/
theorem KPZ.strong_limit_rescale_and_moments_holds : KPZ.strong_limit_rescale_and_moments.Stmt :=
  KPZ.strong_limit_rescale_and_moments_holds_of
    KPZ.periodicBoxBounds
    KPZ.periodicHighValues
    KPZ.stationaryHeightBounds

end
