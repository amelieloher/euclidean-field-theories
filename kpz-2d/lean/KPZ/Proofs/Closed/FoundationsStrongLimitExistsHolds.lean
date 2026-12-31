module

public import KPZ.Statements.Sec11.LimitSteps
import KPZ.Proofs.Closed.FoundationsScaledHeightEstimatesHolds
import KPZ.Proofs.Closed.ScaledKernelEstimatesHolds
import KPZ.Proofs.Sec11.LimitExistence

/-!
# `KPZ.Foundations.strong_limit_exists_holds`

The conditional proof `KPZ.Foundations.strong_limit_exists_holds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.strong_limit_exists.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.strong_limit_exists_holds : KPZ.Foundations.strong_limit_exists.Stmt :=
  KPZ.Foundations.strong_limit_exists_holds_of
    KPZ.scaled_kernel_estimates_holds
    KPZ.Foundations.scaled_height_estimates_holds

end
