module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# YMFlow.Lib.Misc.XU4

Library subject `Misc`: small lemmas with the same type in an M1 and an M2 proof, copied here from the M2 proof unchanged
except for the namespace (and `private` dropped). Sources:

- `rho_facts`: `YMFlow.M2.Proofs.MaxwellSymbol` (this text) and `YMFlow.M1.Proofs.Maxwell` (`rho2_facts`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

theorem rho_facts (Cb : ℝ) (hC : 0 ≤ Cb) :
    0 < 1 / (8 * (Cb + 1)) ∧ 1 / (8 * (Cb + 1)) ≤ 1 / 4 ∧
      8 * Cb * (1 / (8 * (Cb + 1))) ^ 2 ≤ 1 := by
  have h1 : 0 < 8 * (Cb + 1) := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ h1 (by norm_num)]
    linarith
  · rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
    nlinarith

end YMFlow.Lib.Misc
