module

public import KPZ.Statements.Foundations.Value
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowMass
import KPZ.Proofs.Foundations.Flow.InterpolationMain
import KPZ.Proofs.Foundations.Flow.Value.Moment

/-!
# `KPZ.Foundations.valueMoment`

The conditional proof `KPZ.Foundations.valueMoment_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.ValueMoment.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.valueMoment : KPZ.Foundations.ValueMoment.Stmt :=
  KPZ.Foundations.valueMoment_of
    KPZ.Foundations.interpolation
    KPZ.Foundations.flowMass
    KPZ.Foundations.flowBasic

end
