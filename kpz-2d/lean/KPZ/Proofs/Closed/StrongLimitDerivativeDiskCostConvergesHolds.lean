module

public import KPZ.Statements.Sec11.Derivative
import KPZ.Proofs.Closed.StationaryHeightBounds
import KPZ.Proofs.Closed.StrongLimitExistsAndFixedTimePropertiesHolds
import KPZ.Proofs.Sec10.Boxes
import KPZ.Proofs.Sec11.Derivative

/-!
# `KPZ.strong_limit_derivative_disk_cost_converges_holds`

The conditional proof `KPZ.strong_limit_derivative_disk_cost_converges_holds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.strong_limit_derivative_disk_cost_converges.Stmt`, without hypotheses. -/
theorem KPZ.strong_limit_derivative_disk_cost_converges_holds : KPZ.strong_limit_derivative_disk_cost_converges.Stmt :=
  KPZ.strong_limit_derivative_disk_cost_converges_holds_of
    KPZ.periodicBoxBounds
    KPZ.stationaryHeightBounds
    KPZ.strong_limit_exists_and_fixed_time_properties_holds

end
