module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! A scalar Gaussian power estimate for P2:L5600–5603. -/

public section

namespace SigmaModel.ShortRotation

private theorem scaled_power_bound {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    x ^ p * Real.exp (-x ^ 2 / 4) ≤ Real.exp (p ^ 2) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hp.ne', zero_mul]
    positivity
  · rw [Real.rpow_def_of_pos h, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hl := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos h) hp.le
    nlinarith only [hl, sq_nonneg (x - 2 * p), hp.le]

/-- A Gaussian absorbs a positive real power at the inverse square-root scale. -/
theorem gaussian_power_le {B p s : ℝ} (hB : 0 < B) (hp : 0 < p) (hs : 0 ≤ s) :
    Real.exp (-B * s ^ 2 / 2) * s ^ p ≤
      Real.exp (p ^ 2) * B ^ (-p / 2) * Real.exp (-B * s ^ 2 / 4) := by
  have hscale : (Real.sqrt B * s) ^ p = B ^ (p / 2) * s ^ p := by
    rw [Real.mul_rpow (Real.sqrt_nonneg _) hs, Real.sqrt_eq_rpow, ← Real.rpow_mul hB.le]
    congr 2
    ring
  have h := scaled_power_bound hp (mul_nonneg (Real.sqrt_nonneg B) hs)
  rw [hscale, mul_pow, Real.sq_sqrt hB.le, show -(B * s ^ 2) = -B * s ^ 2 by ring] at h
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ B ^ (-p / 2))
  have he : B ^ (-p / 2) * B ^ (p / 2) = 1 := by
    rw [← Real.rpow_add hB, show -p / 2 + p / 2 = 0 by ring, Real.rpow_zero]
  have h'' : s ^ p * Real.exp (-B * s ^ 2 / 4) ≤
      B ^ (-p / 2) * Real.exp (p ^ 2) := by
    rwa [← mul_assoc, ← mul_assoc, he, one_mul] at h'
  calc
    _ = (s ^ p * Real.exp (-B * s ^ 2 / 4)) * Real.exp (-B * s ^ 2 / 4) := by
      rw [mul_assoc, ← Real.exp_add, show -B * s ^ 2 / 4 + -B * s ^ 2 / 4 =
        -B * s ^ 2 / 2 by ring, mul_comm]
    _ ≤ _ := by
      rw [mul_comm (Real.exp (p ^ 2))]
      exact mul_le_mul_of_nonneg_right h'' (Real.exp_pos _).le

end SigmaModel.ShortRotation
