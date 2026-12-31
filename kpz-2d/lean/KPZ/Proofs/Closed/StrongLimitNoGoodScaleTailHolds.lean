module

public import KPZ.Statements.Sec11.Meetings
import KPZ.Proofs.Closed.StrongLimitExistsAndFixedTimePropertiesHolds
import KPZ.Proofs.Closed.StrongLimitMeetingIntervalPositiveProbabilityHolds
import KPZ.Proofs.Closed.StrongLimitRescaleAndMomentsHolds
import KPZ.Proofs.Closed.StrongLimitWindowBoundsHolds
import KPZ.Proofs.Sec11.GoodScales

/-!
# `KPZ.strong_limit_no_good_scale_tail_holds`

The conditional proof `KPZ.strong_limit_no_good_scale_tail_holds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.strong_limit_no_good_scale_tail.Stmt`, without hypotheses. -/
theorem KPZ.strong_limit_no_good_scale_tail_holds : KPZ.strong_limit_no_good_scale_tail.Stmt :=
  KPZ.strong_limit_no_good_scale_tail_holds_of
    KPZ.strong_limit_meeting_interval_positive_probability_holds
    KPZ.strong_limit_window_bounds_holds
    KPZ.strong_limit_rescale_and_moments_holds
    KPZ.strong_limit_exists_and_fixed_time_properties_holds

end
