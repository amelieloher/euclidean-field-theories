module

public import KPZ.Statements.Foundations.FlowLaw
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Future.Variance

/-!
# `KPZ.Foundations.condVarianceLaw`

The conditional proof `KPZ.Foundations.condVarianceLaw_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.CondVarianceLaw.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.condVarianceLaw : KPZ.Foundations.CondVarianceLaw.Stmt :=
  KPZ.Foundations.condVarianceLaw_of
    KPZ.Foundations.flowBasic

end
