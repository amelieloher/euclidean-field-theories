module

public import SigmaModel.Defs.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar remaining-stiffness estimates for L7888 and L7906–L7908. -/

public section

namespace SigmaModel.FieldScaleAux

open Real

theorem branch_le_one : (2 * π)⁻¹ ≤ (1 : ℝ) :=
  (inv_le_iff_one_le_mul₀ (by positivity)).2 (by linarith [pi_gt_three])

theorem denominator_pos {n : ℕ} (hn : 3 ≤ n) : 0 < (n : ℝ) - 2 := by
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- A lower slope bound for the length exponent on strengths at least one. -/
theorem strength_difference_le {n : ℕ} (hn : 3 ≤ n) {x y : ℝ}
    (hx : 1 ≤ x) (hxy : x ≤ y) :
    y - x ≤ ((n : ℝ) - 2) * (logLength n y - logLength n x) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hy₀ := hx₀.trans_le hxy
  have hlog := log_le_sub_one_of_pos (div_pos hy₀ hx₀)
  rw [log_div hy₀.ne' hx₀.ne'] at hlog
  have hdiv : y / x - 1 ≤ y - x := by
    rw [← div_self hx₀.ne', ← sub_div]
    exact div_le_self (sub_nonneg.mpr hxy) hx
  have heq : ((n : ℝ) - 2) * (logLength n y - logLength n x) =
      2 * π * (y - x) - (log y - log x) := by
    unfold logLength
    rw [← sub_div, mul_div_cancel₀ _ (denominator_pos hn).ne']
    ring
  rw [heq]
  linarith only [hlog.trans hdiv,
    mul_nonneg (show 0 ≤ 2 * π - 2 by linarith [pi_gt_three]) (sub_nonneg.mpr hxy)]

/-- A grid length with log exponent below the available budget lies in the grid. -/
theorem grid_le_of_budget {n L k : ℕ} {H β : ℝ} (hL : 1 < (L : ℝ))
    (h : logLength n H ≤ logLength n β - log ((L : ℝ) ^ k)) :
    k ≤ gridTop n L H β := by
  unfold gridTop
  apply Nat.le_floor
  apply (le_div_iff₀ (log_pos hL)).2
  rw [← log_pow]
  linarith

/-- Existence with a prescribed lower strength bound on the increasing branch. -/
theorem exists_remaining_ge {n : ℕ} (hn : 3 ≤ n) {β r H : ℝ}
    (hr : 1 ≤ r) (hβ : (2 * π)⁻¹ ≤ β) (hH : (2 * π)⁻¹ ≤ H)
    (h : logLength n H ≤ logLength n β - log r) :
    ∃ b, IsRemaining n β r b ∧ H ≤ b := by
  obtain ⟨b, hb⟩ := exists_isRemaining hn hr hβ
    (((logLength_strictMonoOn hn).monotoneOn le_rfl hH hH).trans h)
  refine ⟨b, hb, ((logLength_strictMonoOn hn).le_iff_le hH hb.2.2.1).mp ?_⟩
  rwa [hb.2.2.2]

end SigmaModel.FieldScaleAux
