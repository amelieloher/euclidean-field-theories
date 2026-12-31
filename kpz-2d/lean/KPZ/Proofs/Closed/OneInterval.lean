module

public import KPZ.Statements.Sec05.Interval
import KPZ.Proofs.Closed.HeightChange
import KPZ.Proofs.Closed.MaximiserEnergy
import KPZ.Proofs.Closed.MultiplierComparison
import KPZ.Proofs.Closed.ValueAlongFlow
import KPZ.Proofs.Sec05.Interval

/-!
# `KPZ.oneInterval`

The conditional proof `KPZ.oneInterval_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.OneInterval.Stmt`, without hypotheses. -/
theorem KPZ.oneInterval : KPZ.OneInterval.Stmt :=
  KPZ.oneInterval_of
    KPZ.valueAlongFlow
    KPZ.multiplierComparison
    KPZ.heightChange
    KPZ.maximiserEnergy

end
