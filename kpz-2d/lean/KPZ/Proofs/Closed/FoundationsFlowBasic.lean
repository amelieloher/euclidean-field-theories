module

public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Closed.FoundationsKernelBound
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Flow.Basic

/-!
# `KPZ.Foundations.flowBasic`

The conditional proof `KPZ.Foundations.flowBasic_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.FlowBasic.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.flowBasic : KPZ.Foundations.FlowBasic.Stmt :=
  KPZ.Foundations.flowBasic_of
    KPZ.Foundations.kernelBound
    KPZ.Foundations.jointTime

end
