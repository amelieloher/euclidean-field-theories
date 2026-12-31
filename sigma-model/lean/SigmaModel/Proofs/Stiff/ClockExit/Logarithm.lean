module

public import SigmaModel.Defs.Scales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithm estimates for CompactClockExit, P2:L3039–3043 and L3056–3058

The tangent estimate and the slope calculation adapt the private estimates
in this repository's Drift/Phi/Increment.lean and Drift/Grid/Scales.lean
(L2642, L2646–2651).
-/

public section

open Real

namespace SigmaModel.CompactClockExit

/-- The error of the tangent to the logarithm, with a bound valid for both
orders of the two positive arguments. -/
theorem log_tangent_error {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |log y - log x - (y - x) / x| ≤ (y - x) ^ 2 / (x * y) := by
  have hup := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have hlo := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne', ← div_self hx.ne', ← sub_div] at hup
  rw [Real.log_div hy.ne' hx.ne', inv_div] at hlo
  rw [abs_of_nonpos (sub_nonpos.mpr hup)]
  calc
    _ ≤ (y - x) / x - (1 - x / y) := by linarith only [hlo]
    _ = _ := by field_simp

/-- Secant bounds for log length on strengths at least one. -/
theorem logLength_slopes {n : ℕ} (hd : (n : ℝ) - 2 ≠ 0) {x y : ℝ}
    (hx : 1 ≤ x) (hxy : x ≤ y) :
    (2 * π - 1) * (y - x) ≤ ((n : ℝ) - 2) * (logLength n y - logLength n x) ∧
      ((n : ℝ) - 2) * (logLength n y - logLength n x) ≤ 2 * π * (y - x) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hy₀ := hx₀.trans_le hxy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy₀ hx₀)
  rw [Real.log_div hy₀.ne' hx₀.ne', ← div_self hx₀.ne', ← sub_div] at hlog
  have hdiv := div_le_self (sub_nonneg.mpr hxy) hx
  unfold logLength
  rw [← sub_div, mul_div_cancel₀ _ hd]
  constructor
  · linarith only [hlog.trans hdiv]
  · linarith only [Real.log_le_log hx₀ hxy]

end SigmaModel.CompactClockExit

