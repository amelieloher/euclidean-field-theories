module

public import KPZ.Statements.Foundations.FlowLaw
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Transform

/-!
# `KPZ.Foundations.flowTransform`

The conditional proof `KPZ.Foundations.flowTransform_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.FlowTransform.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.flowTransform : KPZ.Foundations.FlowTransform.Stmt :=
  KPZ.Foundations.flowTransform_of
    KPZ.Foundations.flowBasic

end
