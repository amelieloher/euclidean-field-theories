module

public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Laplace.Laplace05

/-!
# YMFlow.Lib.Misc.XT2

Library subject `Misc`: a declaration held by two M3 proofs, copied here from one of them unchanged except for its
namespace and the names of the library lemmas it uses. Sources:

- `YMFlow.M3.Proofs.Planes.VSym` (`transField_zero`, the canonical copy)
- `YMFlow.M3.Proofs.Retained` (the same statement)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow

variable {N : ℕ}

/-- At `t = 0` the transported field is `exp(A)` itself. -/
theorem transField_zero (X : Lie N) (A : Field ℤ (Lie N)) : transField X 0 A = expMul A 1 := by
  funext e
  simp only [transField, Upsilon_zero, Lib.SUChart.matAct_one, Lib.Laplace.magField_zero]
  rfl

end YMFlow.Lib.Misc
