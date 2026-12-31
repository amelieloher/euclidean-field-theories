module

public import KPZ.Statements.Foundations.Value
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowMass
import KPZ.Proofs.Foundations.Flow.InterpolationMain
import KPZ.Proofs.Foundations.Flow.Value

/-!
# `KPZ.Foundations.valueDrift`

The conditional proof `KPZ.Foundations.valueDrift_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.ValueDrift.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.valueDrift : KPZ.Foundations.ValueDrift.Stmt :=
  KPZ.Foundations.valueDrift_of
    KPZ.Foundations.interpolation
    KPZ.Foundations.flowMass
    KPZ.Foundations.flowBasic

end
