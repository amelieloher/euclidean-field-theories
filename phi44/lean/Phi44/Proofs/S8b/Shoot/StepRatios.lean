module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-! Conversion of the one-step coupling and derivative ratios to the
inverse and logarithmic recurrences in paper line 2312. -/

namespace Phi44.Proofs

private theorem shooting_log_ratio_error {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hh : |-x| < 1 := by rw [abs_neg]; linarith only [hx]
  have h := Real.abs_log_sub_add_sum_range_le hh 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero, div_one,
    sub_neg_eq_add, abs_neg, show 1 + 1 = (2 : ℕ) by decide] at h
  have he : |Real.log (1 + x) - x| = |-x + Real.log (1 + x)| := by
    congr 1
    ring
  rw [he]
  refine h.trans ((div_le_iff₀ (by linarith only [hx] : 0 < 1 - |x|)).2 ?_)
  rw [sq_abs]
  nlinarith only [mul_nonneg (show 0 ≤ 1 - 2 * |x| by linarith only [hx]) (sq_nonneg x)]

/-- If the one-step ratios differ from one by `p` and `q`, their
quadratic errors yield the two accumulated recurrences. -/
public theorem shooting_step_ratios {G a β p q D E P Q : ℝ}
    (hG : 0 < G) (ha : 0 ≤ a) 
    (hp : |p| ≤ 1 / 2) (hq : |q| ≤ 1 / 2)
    (hp₁ : |p| ≤ P * G) (hq₁ : |q| ≤ Q * G)
    (hp₂ : |p + β * G| ≤ D * (G ^ 2 + a))
    (hq₂ : |q + β * G / 3| ≤ E * (G ^ 2 + a)) :
    |(G * (1 + p))⁻¹ - G⁻¹ - β| ≤ (D + 2 * P ^ 2) * G + D * (a / G) ∧
    |Real.log (1 + q) - Real.log (1 + p) / 3| ≤
      (E + D / 3 + 2 * Q ^ 2 + 2 * P ^ 2 / 3) * (G ^ 2 + a) := by
  have hp₀ : 0 < 1 + p := by linarith only [(abs_le.mp hp).1]
  have hpSq : p ^ 2 ≤ P ^ 2 * G ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hp₁ 2
    simpa only [sq_abs, mul_pow] using hh
  have hqSq : q ^ 2 ≤ Q ^ 2 * G ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hq₁ 2
    simpa only [sq_abs, mul_pow] using hh
  constructor
  · have he : (G * (1 + p))⁻¹ - G⁻¹ - β = -(p + β * G) / G + p ^ 2 / (G * (1 + p)) := by
      field_simp [hG.ne', hp₀.ne']
      ring
    rw [he]
    refine (abs_add_le ..).trans ?_
    rw [abs_div, abs_neg, abs_of_pos hG, abs_div, abs_of_nonneg (by positivity : 0 ≤ p ^ 2),
      abs_of_pos (mul_pos hG hp₀)]
    have h₁ := div_le_div_of_nonneg_right hp₂ hG.le
    have h₂ : p ^ 2 / (G * (1 + p)) ≤ 2 * P ^ 2 * G := by
      rw [div_le_iff₀ (mul_pos hG hp₀)]
      have hp' : 1 / 2 ≤ 1 + p := by linarith only [(abs_le.mp hp).1]
      nlinarith only [hpSq, mul_le_mul_of_nonneg_left hp' (show 0 ≤ 2 * P ^ 2 * G ^ 2 by positivity)]
    calc
      _ ≤ D * (G ^ 2 + a) / G + 2 * P ^ 2 * G := add_le_add h₁ h₂
      _ = _ := by field_simp [hG.ne']; ring
  · have hLp := shooting_log_ratio_error hp
    have hLq := shooting_log_ratio_error hq
    have hlin : |q - p / 3| ≤ (E + D / 3) * (G ^ 2 + a) := by
      rw [show q - p / 3 = (q + β * G / 3) - (p + β * G) / 3 by ring]
      refine (abs_sub ..).trans ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hp₂' := div_le_div_of_nonneg_right hp₂ (by norm_num : (0 : ℝ) ≤ 3)
      linarith only [hp₂', hq₂, show (E + D / 3) * (G ^ 2 + a) =
        E * (G ^ 2 + a) + D * (G ^ 2 + a) / 3 by ring]
    rw [show Real.log (1 + q) - Real.log (1 + p) / 3 =
      ((Real.log (1 + q) - q) - (Real.log (1 + p) - p) / 3) + (q - p / 3) by ring]
    refine (abs_add_le ..).trans ?_
    have hlog : |(Real.log (1 + q) - q) - (Real.log (1 + p) - p) / 3| ≤
        2 * q ^ 2 + 2 * p ^ 2 / 3 := by
      refine (abs_sub ..).trans ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      exact add_le_add hLq (div_le_div_of_nonneg_right hLp (by norm_num))
    refine (add_le_add hlog hlin).trans ?_
    nlinarith only [hpSq, hqSq, mul_nonneg (sq_nonneg P) ha, mul_nonneg (sq_nonneg Q) ha]

end Phi44.Proofs
