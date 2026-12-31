module

public import KPZ.Statements.Sec09b.Local
import KPZ.Proofs.Closed.IntervalTiltBounds
import KPZ.Proofs.Closed.MeanAndHighValues
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Sec09b.Local

/-!
# `KPZ.intervalEffectLocal`

The conditional proof `KPZ.intervalEffectLocal_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.IntervalEffectLocal.Stmt`, without hypotheses. -/
theorem KPZ.intervalEffectLocal : KPZ.IntervalEffectLocal.Stmt :=
  KPZ.intervalEffectLocal_of
    KPZ.intervalTilt_bounds
    KPZ.meanAndHighValues
    KPZ.sizeGrows

end
