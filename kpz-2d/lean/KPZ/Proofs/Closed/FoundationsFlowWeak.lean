module

public import KPZ.Statements.Foundations.Equation
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowSmoothing
import KPZ.Proofs.Foundations.Flow.Weak.WeakEquation

/-!
# `KPZ.Foundations.flowWeak`

The conditional proof `KPZ.Foundations.flowWeak_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.FlowWeak.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.flowWeak : KPZ.Foundations.FlowWeak.Stmt :=
  KPZ.Foundations.flowWeak_of
    KPZ.Foundations.flowSmoothing
    KPZ.Foundations.flowBasic

end
