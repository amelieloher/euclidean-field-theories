module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Absorbing the outgoing quartic coefficient

At paper lines 1495–1505, the three coefficient contributions fit
within the allowance at size ε′ when ε′ is at least nine tenths of ε.
-/

namespace Phi44.Proofs.Ord24

/-- For the entrywise estimate the middle contribution can use half
the allowance. The last contribution fits within the remaining margin. -/
public theorem quarticEntryAbsorption {ε ε' K a b c : ℝ} (hε : 0 ≤ ε)
    (hε' : 9 / 10 * ε ≤ ε') (hK : 0 ≤ K) (ha : a ≤ K / 4) (hb : b ≤ K / 2) (hc : c ≤ K / 20) :
    (a + b + c) * ε ^ 2 ≤ K * ε' ^ 2 := by
  have hp : 0 ≤ 9 / 10 * ε := by positivity
  have hs := pow_le_pow_left₀ hp hε' 2
  calc
    _ ≤ (4 / 5 * K) * ε ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [ha, hb, hc]) (sq_nonneg _)
    _ ≤ K * (9 / 10 * ε) ^ 2 := by
      nlinarith only [mul_nonneg hK (sq_nonneg ε)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hK

end Phi44.Proofs.Ord24
