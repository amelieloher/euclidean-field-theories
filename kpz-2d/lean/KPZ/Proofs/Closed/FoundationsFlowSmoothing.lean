module

public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsKernelBound
import KPZ.Proofs.Foundations.Flow.Smoothing

/-!
# `KPZ.Foundations.flowSmoothing`

The conditional proof `KPZ.Foundations.flowSmoothing_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.FlowSmoothing.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.flowSmoothing : KPZ.Foundations.FlowSmoothing.Stmt :=
  KPZ.Foundations.flowSmoothing_of
    KPZ.Foundations.kernelBound
    KPZ.Foundations.flowBasic

end
