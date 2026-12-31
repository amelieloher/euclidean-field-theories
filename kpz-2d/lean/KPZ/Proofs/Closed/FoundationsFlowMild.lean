module

public import KPZ.Statements.Foundations.Equation
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowSmoothing
import KPZ.Proofs.Foundations.Flow.Weak.MildEquation

/-!
# `KPZ.Foundations.flowMild`

The conditional proof `KPZ.Foundations.flowMild_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.FlowMild.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.flowMild : KPZ.Foundations.FlowMild.Stmt :=
  KPZ.Foundations.flowMild_of
    KPZ.Foundations.flowSmoothing
    KPZ.Foundations.flowBasic

end
