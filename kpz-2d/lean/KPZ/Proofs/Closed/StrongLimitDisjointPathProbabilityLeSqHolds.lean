module

public import KPZ.Statements.Sec11.Meetings
import KPZ.Proofs.Closed.StrongLimitMaxCompositionAllTimesHolds
import KPZ.Proofs.Closed.StrongLimitWindowBoundsHolds
import KPZ.Proofs.Sec10.Boxes
import KPZ.Proofs.Sec11.Disjoint

/-!
# `KPZ.strong_limit_disjoint_path_probability_le_sq_holds`

The conditional proof `KPZ.strong_limit_disjoint_path_probability_le_sq_holds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.strong_limit_disjoint_path_probability_le_sq.Stmt`, without hypotheses. -/
theorem KPZ.strong_limit_disjoint_path_probability_le_sq_holds : KPZ.strong_limit_disjoint_path_probability_le_sq.Stmt :=
  KPZ.strong_limit_disjoint_path_probability_le_sq_holds_of
    KPZ.strong_limit_max_composition_all_times_holds
    KPZ.strong_limit_window_bounds_holds
    KPZ.periodicBoxBounds

end
