module

public import KPZ.Statements.Foundations.Equation
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowSmoothing
import KPZ.Proofs.Closed.FoundationsFlowWeak
import KPZ.Proofs.Foundations.Flow.Existence

/-!
# `KPZ.Foundations.flowSolves_partExistence`

The conditional proof `KPZ.Foundations.flowSolves_partExistence_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.FlowSolves.partExistence.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.flowSolves_partExistence : KPZ.Foundations.FlowSolves.partExistence.Stmt :=
  KPZ.Foundations.flowSolves_partExistence_of
    KPZ.Foundations.flowWeak
    KPZ.Foundations.flowSmoothing
    KPZ.Foundations.flowBasic

end
