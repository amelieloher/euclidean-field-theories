module

public import KPZ.Statements.Sec11.Attraction
import KPZ.Proofs.Closed.StrongLimitMaxCompositionAllTimesHolds
import KPZ.Proofs.Closed.StrongLimitNoGoodScaleTailHolds
import KPZ.Proofs.Closed.StrongLimitRescaleAndMomentsHolds
import KPZ.Proofs.Closed.StrongLimitSlowMaximizersHolds
import KPZ.Proofs.Sec11.Families

/-!
# `KPZ.strong_limit_attracts_moving_heights_holds`

The conditional proof `KPZ.strong_limit_attracts_moving_heights_holds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.strong_limit_attracts_moving_heights.Stmt`, without hypotheses. -/
theorem KPZ.strong_limit_attracts_moving_heights_holds : KPZ.strong_limit_attracts_moving_heights.Stmt :=
  KPZ.strong_limit_attracts_moving_heights_holds_of
    KPZ.strong_limit_slow_maximizers_holds
    KPZ.strong_limit_no_good_scale_tail_holds
    KPZ.strong_limit_rescale_and_moments_holds
    KPZ.strong_limit_max_composition_all_times_holds

end
