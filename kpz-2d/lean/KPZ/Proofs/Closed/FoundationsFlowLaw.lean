module

public import KPZ.Statements.Foundations.FlowLaw
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Future

/-!
# `KPZ.Foundations.flowLaw`

The conditional proof `KPZ.Foundations.flowLaw_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.FlowLaw.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.flowLaw : KPZ.Foundations.FlowLaw.Stmt :=
  KPZ.Foundations.flowLaw_of
    KPZ.Foundations.flowBasic

end
