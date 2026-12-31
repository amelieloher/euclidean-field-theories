module

public import KPZ.Statements.Foundations.FlowLaw
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Future.Freeze

/-!
# `KPZ.Foundations.futureLaw`

The conditional proof `KPZ.Foundations.futureLaw_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.FutureLaw.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.futureLaw : KPZ.Foundations.FutureLaw.Stmt :=
  KPZ.Foundations.futureLaw_of
    KPZ.Foundations.flowBasic

end
