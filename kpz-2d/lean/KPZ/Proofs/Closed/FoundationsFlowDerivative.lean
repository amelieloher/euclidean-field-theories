module

public import KPZ.Statements.Foundations.FlowMass
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Mass

/-!
# `KPZ.Foundations.flowDerivative`

The conditional proof `KPZ.Foundations.flowDerivative_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.FlowDerivative.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.flowDerivative : KPZ.Foundations.FlowDerivative.Stmt :=
  KPZ.Foundations.flowDerivative_of
    KPZ.Foundations.flowBasic

end
