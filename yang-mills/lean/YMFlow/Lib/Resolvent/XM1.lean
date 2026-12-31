module

public import YMFlow.Paper.Defs.S11

/-!
# YMFlow.Lib.Resolvent.XM1

Library subject `Resolvent`: one declaration for each group of copies found among the M2
proofs. Sources:

- `YMFlow.M2.Proofs.DetInterp.zero_tmul`, `DetInterp.tmul_zero` (DetInterp/Deriv)
-/

public section

namespace YMFlow.Lib.Resolvent

open YMFlow

theorem tkernel_zero_mul {ι ι' ι'' : Type} [Fintype ι'] (X : TKernel ι' ι'') :
    (0 : TKernel ι ι').mul X = 0 := by
  funext n y y''; simp [TKernel.mul, KernelM.comp]

theorem tkernel_mul_zero {ι ι' ι'' : Type} [Fintype ι'] (X : TKernel ι ι') :
    X.mul (0 : TKernel ι' ι'') = 0 := by
  funext n y y''; simp [TKernel.mul, KernelM.comp]

end YMFlow.Lib.Resolvent
