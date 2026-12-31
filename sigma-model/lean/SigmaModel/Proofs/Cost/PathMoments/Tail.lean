module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tail truncation for CostPathMoments (L5062–L5072)

The cutoff is the inverse square root of the parent stiffness. The larger moment
absorbs the deterministic bound on the incoming rotation.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostPathMoments

/-- Split a nonnegative error into its small part and a higher power. -/
theorem split_error {d δ m : ℝ} (hd : 0 ≤ d) (hδ : 0 < δ) (hm : 1 ≤ m) :
    d ≤ δ + δ ^ (1 - m) * d ^ m := by
  by_cases h : d ≤ δ
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have hd' : 0 < d := hδ.trans (lt_of_not_ge h)
    have hn : 1 ≤ d / δ := (le_div_iff₀ hδ).2 (by linarith)
    have he : d ≤ δ ^ (1 - m) * d ^ m := by
      have hpow := Real.one_le_rpow hn (show 0 ≤ m - 1 by linarith)
      rw [Real.div_rpow hd hδ.le, le_div_iff₀ (Real.rpow_pos_of_pos hδ _),
        one_mul] at hpow
      have hh := mul_le_mul_of_nonneg_right hpow
        (show 0 ≤ δ ^ (1 - m) * d by positivity)
      rw [show (1 - m : ℝ) = -(m - 1) by ring, Real.rpow_neg hδ.le] at hh
      rw [show δ ^ (m - 1) * ((δ ^ (m - 1))⁻¹ * d) = d by
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hδ (m - 1))]] at hh
      rw [show d ^ (m - 1) * ((δ ^ (m - 1))⁻¹ * d) =
          (δ ^ (m - 1))⁻¹ * (d ^ (m - 1) * d ^ (1 : ℝ)) by
        rw [Real.rpow_one]; ring, ← Real.rpow_add hd',
        show m - 1 + 1 = m by ring, ← Real.rpow_neg hδ.le,
        show -(m - 1) = 1 - m by ring] at hh
      exact hh
    exact he.trans (le_add_of_nonneg_left hδ.le)

/-- A bounded incoming power times the local error admits an integrable majorant. -/
theorem weighted_error {p b f d : ℝ} (hp : 0 ≤ p) (hb : 1 ≤ b)
    (hf : 0 ≤ f) (hfb : f ≤ b ^ (p / 2)) (hd : 0 ≤ d) :
    f * d ≤ b ^ (-(1 / 2 : ℝ)) * f +
      b ^ (p / 2 + (3 * p + 2) / 2) * d ^ (3 * p + 3) := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have h := mul_le_mul_of_nonneg_left
    (split_error hd (Real.rpow_pos_of_pos hb' (-(1 / 2 : ℝ)))
      (show 1 ≤ 3 * p + 3 by linarith)) hf
  rw [mul_add, ← Real.rpow_mul hb'.le] at h
  refine h.trans ?_
  rw [mul_comm f (b ^ (-(1 / 2 : ℝ)))]
  apply add_le_add_right
  calc
    f * (b ^ (-(1 / 2 : ℝ) * (1 - (3 * p + 3))) * d ^ (3 * p + 3))
      ≤ b ^ (p / 2) * (b ^ (-(1 / 2 : ℝ) * (1 - (3 * p + 3))) *
          d ^ (3 * p + 3)) := mul_le_mul_of_nonneg_right hfb (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← Real.rpow_add hb']
      congr 2
      ring

/-- The high moment of the error provides the absolute, summable tail budget. -/
theorem tail_budget {p b C : ℝ} (hb : 1 ≤ b) (hC : 0 ≤ C) :
    b ^ (p / 2 + (3 * p + 2) / 2) *
      (C * b ^ (-(2 / 3 : ℝ))) ^ (3 * p + 3) = C ^ (3 * p + 3) * b⁻¹ := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul hb'.le,
    mul_comm (C ^ (3 * p + 3)), ← mul_assoc, ← Real.rpow_add hb']
  rw [show p / 2 + (3 * p + 2) / 2 + -(2 / 3 : ℝ) * (3 * p + 3) = -1 by ring,
    Real.rpow_neg_one, mul_comm]

end SigmaModel.CostPathMoments
