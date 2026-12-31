module

public import KPZ.Statements.Sec05.Stopped
import KPZ.Proofs.Closed.FoundationsKillingBound
import KPZ.Proofs.Sec05.Stopped

/-!
# `KPZ.stoppedEnergy`

The conditional proof `KPZ.stoppedEnergy_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.StoppedEnergy.Stmt`, without hypotheses. -/
theorem KPZ.stoppedEnergy : KPZ.StoppedEnergy.Stmt :=
  KPZ.stoppedEnergy_of
    KPZ.Foundations.killingBound

end
