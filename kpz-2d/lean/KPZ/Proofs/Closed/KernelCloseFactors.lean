module

public import KPZ.Statements.Sec05.Kernel
import KPZ.Proofs.Foundations.FeynmanKacRegularity
import KPZ.Proofs.Sec05.Gauss
import KPZ.Proofs.Sec05.Kernel

/-!
# `KPZ.kernelCloseFactors`

The conditional proof `KPZ.kernelCloseFactors_of` applied to the proofs of its hypotheses.
-/

public section

/-- `KPZ.KernelCloseFactors.Stmt`, without hypotheses. -/
theorem KPZ.kernelCloseFactors : KPZ.KernelCloseFactors.Stmt :=
  KPZ.kernelCloseFactors_of
    KPZ.gaussianPairForm
    KPZ.Foundations.feynmanKacRegularity

end
