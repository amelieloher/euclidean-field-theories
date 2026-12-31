module

public import KPZ.Statements.Sec11.Existence
import KPZ.Proofs.Closed.FoundationsStrongLimitExistsHolds
import KPZ.Proofs.Closed.FoundationsStrongLimitFixedTimeMaximumHolds
import KPZ.Proofs.Sec11.FixedTimes

/-!
# `KPZ.strong_limit_exists_and_fixed_time_properties_holds`

The conditional proof `KPZ.strong_limit_exists_and_fixed_time_properties_holds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.strong_limit_exists_and_fixed_time_properties.Stmt`, without hypotheses. -/
theorem KPZ.strong_limit_exists_and_fixed_time_properties_holds : KPZ.strong_limit_exists_and_fixed_time_properties.Stmt :=
  KPZ.strong_limit_exists_and_fixed_time_properties_holds_of
    KPZ.Foundations.strong_limit_exists_holds
    KPZ.Foundations.strong_limit_fixed_time_maximum_holds

end
