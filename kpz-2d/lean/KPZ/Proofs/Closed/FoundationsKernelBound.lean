module

public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.KernelBound
import KPZ.Proofs.Foundations.Flow.RegularDeriv
import KPZ.Proofs.Foundations.Flow.RegularDeriv.Profile
import KPZ.Proofs.Foundations.Flow.SmoothVersion

/-!
# `KPZ.Foundations.kernelBound`

The conditional proof `KPZ.Foundations.kernelBound_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.Foundations.KernelBound.Stmt`, without hypotheses. -/
theorem KPZ.Foundations.kernelBound : KPZ.Foundations.KernelBound.Stmt :=
  KPZ.Foundations.kernelBound_of
    KPZ.Foundations.regularDeriv
    KPZ.Foundations.smoothVersion
    KPZ.Foundations.profileDerivBound

end
