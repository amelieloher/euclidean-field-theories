module

public import YMFlow.Defs.Field
public import YMFlow.Defs.Group
import YMFlow.Lib.Misc.Misc13

/-!
# YMFlow.Lib.Misc.XU2

Library subject `Misc`: the continuity of `U ↦ |U_p|`, with the same type in an M2 and an M456 proof, copied here
unchanged except for its namespace. Sources:

- `YMFlow.M2.Proofs.SmallBall` (`Lattice.lean`: `continuous_absSU_hol`, this text)
- `YMFlow.M456.Proofs.Sixth` (`continuous_absSU_hol`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow

variable {N : ℕ}

theorem continuous_absSU_hol {L : ℕ+} (p : Plaq (Torus L)) :
    Continuous fun U : Field (Torus L) (SU N) => absSU (hol U p) := by
  have hc : Continuous (absSU : SU N → ℝ) := by
    unfold absSU rho
    exact Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub
      ((Complex.continuous_re.comp (Continuous.matrix_trace continuous_subtype_val)).div_const _)))
  exact hc.comp (Lib.Misc.continuous_hol p)

end YMFlow.Lib.Misc
