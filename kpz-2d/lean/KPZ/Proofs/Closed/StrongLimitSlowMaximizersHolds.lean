module

public import KPZ.Statements.Sec11.Attraction
import KPZ.Proofs.Closed.StrongLimitExistsAndFixedTimePropertiesHolds
import KPZ.Proofs.Closed.StrongLimitRescaleAndMomentsHolds
import KPZ.Proofs.Closed.StrongLimitWindowBoundsHolds
import KPZ.Proofs.Sec11.Confinement

/-!
# `KPZ.strong_limit_slow_maximizers_holds`

The conditional proof `KPZ.strong_limit_slow_maximizers_holds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.strong_limit_slow_maximizers.Stmt`, without hypotheses. -/
theorem KPZ.strong_limit_slow_maximizers_holds : KPZ.strong_limit_slow_maximizers.Stmt :=
  KPZ.strong_limit_slow_maximizers_holds_of
    KPZ.strong_limit_window_bounds_holds
    KPZ.strong_limit_rescale_and_moments_holds
    KPZ.strong_limit_exists_and_fixed_time_properties_holds

end
