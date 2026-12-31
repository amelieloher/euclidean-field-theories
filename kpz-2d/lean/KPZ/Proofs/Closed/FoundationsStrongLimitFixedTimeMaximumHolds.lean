module

public import KPZ.Statements.Sec11.LimitSteps
import KPZ.Proofs.Closed.FoundationsScaledHeightEstimatesHolds
import KPZ.Proofs.Sec11.LimitMaximum

/-!
# `KPZ.Foundations.strong_limit_fixed_time_maximum_holds`

The conditional proof `KPZ.Foundations.strong_limit_fixed_time_maximum_holds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.strong_limit_fixed_time_maximum.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.strong_limit_fixed_time_maximum_holds : KPZ.Foundations.strong_limit_fixed_time_maximum.Stmt :=
  KPZ.Foundations.strong_limit_fixed_time_maximum_holds_of
    KPZ.Foundations.scaled_height_estimates_holds

end
