module

public import KPZ.Statements.Foundations.Equation
import KPZ.Proofs.Closed.FoundationsFlowSolvesPartExistence
import KPZ.Proofs.Foundations.Flow.Uniqueness

/-! The flow solves the KPZ equation, with existence and uniqueness. -/

namespace KPZ.Foundations

/-- The flow is the unique solution of the KPZ equation. -/
public theorem flowSolves : FlowSolves.Stmt :=
  ⟨flowSolves_partExistence, flowSolves_partUniqueness⟩

end KPZ.Foundations
