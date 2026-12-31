module

public import KPZ.Statements.Sec11.LimitSteps
import KPZ.Proofs.Closed.ScaledKernelEstimatesHolds
import KPZ.Proofs.Closed.StationaryHeightBounds
import KPZ.Proofs.Sec11.LimitHeights

/-!
# `KPZ.Foundations.scaled_height_estimates_holds`

The conditional proof `KPZ.Foundations.scaled_height_estimates_holds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.scaled_height_estimates.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.scaled_height_estimates_holds : KPZ.Foundations.scaled_height_estimates.Stmt :=
  KPZ.Foundations.scaled_height_estimates_holds_of
    KPZ.stationaryHeightBounds
    KPZ.scaled_kernel_estimates_holds

end
