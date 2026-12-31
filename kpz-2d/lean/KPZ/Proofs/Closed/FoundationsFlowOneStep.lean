module

public import KPZ.Statements.Foundations.Equation
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Weak.OneStep

/-!
# `KPZ.Foundations.flowOneStep`

The conditional proof `KPZ.Foundations.flowOneStep_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.FlowOneStep.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.flowOneStep : KPZ.Foundations.FlowOneStep.Stmt :=
  KPZ.Foundations.flowOneStep_of
    KPZ.Foundations.flowBasic

end
