module

public import KPZ.Statements.Sec09b.Tilt
import KPZ.Proofs.Closed.IntervalTiltBounds
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Sec09b.Centring

/-!
# `KPZ.intervalEffectBound`

The conditional proof `KPZ.intervalEffectBound_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.IntervalEffectBound.Stmt`, without hypotheses. -/
theorem KPZ.intervalEffectBound : KPZ.IntervalEffectBound.Stmt :=
  KPZ.intervalEffectBound_of
    KPZ.intervalTilt_bounds
    KPZ.sizeGrows

end
