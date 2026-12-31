module

public import KPZ.Statements.Sec11.Units
import KPZ.Proofs.Closed.ScaledKernelEstimatesHolds
import KPZ.Proofs.Closed.StrongLimitExistsAndFixedTimePropertiesHolds
import KPZ.Proofs.Closed.StrongLimitRescaleAndMomentsHolds
import KPZ.Proofs.Sec11.Window

/-!
# `KPZ.strong_limit_window_bounds_holds`

The conditional proof `KPZ.strong_limit_window_bounds_holds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.strong_limit_window_bounds.Stmt`, without hypotheses. -/
theorem KPZ.strong_limit_window_bounds_holds : KPZ.strong_limit_window_bounds.Stmt :=
  KPZ.strong_limit_window_bounds_holds_of
    KPZ.strong_limit_rescale_and_moments_holds
    KPZ.strong_limit_exists_and_fixed_time_properties_holds
    KPZ.scaled_kernel_estimates_holds

end
