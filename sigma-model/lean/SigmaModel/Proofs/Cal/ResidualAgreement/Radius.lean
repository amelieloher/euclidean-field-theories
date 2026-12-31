module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Radius factors in CalResidualAgreement

P2:L4695–4697. The area of the free window is absorbed by decreasing the exponential rate.
-/

public section

namespace SigmaModel.CalResidualAgreement

theorem square_radius_decay {c : ℝ} (hc : 0 < c) (radius : ℕ) :
    let l := radius / 3
    (2 * (l : ℝ) + 1) ^ 2 * Real.exp (-c * l) ≤
      8 * (2 / c) ^ 2 * Real.exp c * Real.exp (-(c / 6) * radius) := by
  intro l
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hradNat : radius ≤ 3 * l + 2 := by dsimp only [l]; omega
  have hrad : (radius : ℝ) ≤ 3 * (l : ℝ) + 2 := by exact_mod_cast hradNat
  have hs := Real.pow_div_factorial_le_exp (c * ((l : ℝ) + 1) / 2) (by positivity) 2
  norm_num at hs
  have he : (2 * (l : ℝ) + 1) ^ 2 ≤ 4 * ((l : ℝ) + 1) ^ 2 := by
    nlinarith
  have hident : 4 * ((l : ℝ) + 1) ^ 2 =
      (8 * (2 / c) ^ 2) * ((c * ((l : ℝ) + 1) / 2) ^ 2 / 2) := by
    field_simp
    ring
  calc
    _ ≤ 4 * ((l : ℝ) + 1) ^ 2 * Real.exp (-c * l) :=
      mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
    _ ≤ (8 * (2 / c) ^ 2) * (Real.exp (c * ((l : ℝ) + 1) / 2) * Real.exp (-c * l)) := by
      rw [hident, mul_assoc]
      gcongr
    _ ≤ _ := by
      rw [mul_assoc (8 * (2 / c) ^ 2) (Real.exp c), ← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hrad hc.le
      nlinarith

end SigmaModel.CalResidualAgreement
