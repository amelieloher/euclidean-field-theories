module

public import KPZ.Statements.Foundations.Killing
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowMass
import KPZ.Proofs.Foundations.Flow.InterpolationMain
import KPZ.Proofs.Foundations.Flow.Killing

/-!
# `KPZ.Foundations.killingBound`

The conditional proof `KPZ.Foundations.killingBound_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.KillingBound.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.killingBound : KPZ.Foundations.KillingBound.Stmt :=
  KPZ.Foundations.killingBound_of
    KPZ.Foundations.interpolation
    KPZ.Foundations.flowMass
    KPZ.Foundations.flowBasic

end
