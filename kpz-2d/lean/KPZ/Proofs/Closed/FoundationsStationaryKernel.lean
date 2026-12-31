module

public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Closed.FoundationsFlowLaw
import KPZ.Proofs.Foundations.Flow.Stationary.Kernel

/-!
# `KPZ.Foundations.stationaryKernel`

The conditional proof `KPZ.Foundations.stationaryKernel_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.StationaryKernel.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.stationaryKernel : KPZ.Foundations.StationaryKernel.Stmt :=
  KPZ.Foundations.stationaryKernel_of
    KPZ.Foundations.flowLaw

end
