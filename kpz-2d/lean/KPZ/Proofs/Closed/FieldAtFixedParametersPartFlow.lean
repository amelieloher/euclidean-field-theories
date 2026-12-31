module

public import KPZ.Statements.Sec05.Field
import KPZ.Proofs.Closed.FoundationsFlowSolvesPartExistence
import KPZ.Proofs.Sec05.Field

/-!
# `KPZ.fieldAtFixedParameters_partFlow`

The conditional proof `KPZ.fieldAtFixedParameters_partFlow_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.FieldAtFixedParameters.partFlow.Stmt`, without hypotheses. -/
theorem KPZ.fieldAtFixedParameters_partFlow : KPZ.FieldAtFixedParameters.partFlow.Stmt :=
  KPZ.fieldAtFixedParameters_partFlow_of
    KPZ.Foundations.flowSolves_partExistence

end
