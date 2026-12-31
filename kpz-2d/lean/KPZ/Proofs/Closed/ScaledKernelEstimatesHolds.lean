module

public import KPZ.Statements.Sec11.Kernels
import KPZ.Proofs.Sec10.Boxes
import KPZ.Proofs.Sec11.Kernels

/-!
# `KPZ.scaled_kernel_estimates_holds`

The conditional proof `KPZ.scaled_kernel_estimates_holds_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.scaled_kernel_estimates.Stmt`, without hypotheses. -/
theorem KPZ.scaled_kernel_estimates_holds : KPZ.scaled_kernel_estimates.Stmt :=
  KPZ.scaled_kernel_estimates_holds_of
    KPZ.periodicBoxBounds

end
