module

public import KPZ.Statements.Sec08.Moments
import KPZ.Proofs.Sec08.MomentKernels.Kernel
import KPZ.Proofs.Sec08.Resolvent

/-!
# `KPZ.moments_partKernel`

The conditional proof `KPZ.moments_partKernel_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Moments.partKernel.Stmt`, without hypotheses. -/
theorem KPZ.moments_partKernel : KPZ.Moments.partKernel.Stmt :=
  KPZ.moments_partKernel_of
    KPZ.resolventMargin

end
