module

public import KPZ.Statements.Sec09b.Tilt
import KPZ.Proofs.Closed.MeanAndHighValues
import KPZ.Proofs.Closed.PartitionDisplacement
import KPZ.Proofs.Sec09b.Tilt

/-!
# `KPZ.intervalTilt_bounds`

The conditional proof `KPZ.intervalTilt_bounds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.IntervalTilt.Stmt`, without hypotheses. -/
theorem KPZ.intervalTilt_bounds : KPZ.IntervalTilt.Stmt :=
  KPZ.intervalTilt_bounds_of
    KPZ.partitionDisplacement
    KPZ.meanAndHighValues

end
