module

public import YMFlow.Paper.Defs.Coupling
public import YMFlow.Lib.Misc.Misc11

/-!
# YMFlow.Lib.Torus.XR1

Library subject `Torus`: a declaration with the same type in an M2 and an M4–M6 proof, copied
here unchanged except for its namespace. Source:

- `YMFlow.M2.Proofs.FVariance` (`Facts.lean`: `plaqRhoZ_periodic`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open YMFlow

variable {N : ℕ}

/-- `ρ(U(p))` at the periodic extension of a torus field is `ρ(U(p))` on the torus. -/
theorem plaqRhoZ_periodic (L : ℕ+) (U : Field (Torus L) (SU N)) :
    plaqRhoZ (periodic L U) = plaqRho U := by
  have h0 : proj L (0 : Pt ℤ) = 0 := by
    funext k
    simp [proj]
  simp only [plaqRhoZ, plaqFn, plaqRho, hol, plaqJ, plaq0, periodic, projLink, Nat.cast_zero,
    zero_smul, zero_add, h0, YMFlow.Lib.Misc.proj_unit]

end YMFlow.Lib.Torus
