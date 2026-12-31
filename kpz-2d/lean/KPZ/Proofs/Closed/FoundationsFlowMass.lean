module

public import KPZ.Statements.Foundations.FlowMass
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Mass.Representation

/-!
# `KPZ.Foundations.flowMass`

The conditional proof `KPZ.Foundations.flowMass_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.FlowMass.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.flowMass : KPZ.Foundations.FlowMass.Stmt :=
  KPZ.Foundations.flowMass_of
    KPZ.Foundations.flowBasic

end
