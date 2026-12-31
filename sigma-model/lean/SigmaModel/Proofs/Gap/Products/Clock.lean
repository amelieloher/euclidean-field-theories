module

public import SigmaModel.Statements.Gap.Summation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint bounds for the three-component gap estimates

The clock difference from L253 and P2:L6280–6284 controls both
`GapInsertionProduct` and `GapThreeWeightedSum` (P2:L6318–6323).
-/

public section

namespace SigmaModel.GapInsertionProduct

open Real

private theorem clock_difference_le {L J l t : ℕ} {B H β : ℝ} {b G : ℕ → ℝ}
    (h : GapScaleControl 3 L J B H β b G) (hH : 1 ≤ H) (hlt : l ≤ t) (ht : t ≤ J) :
    2 * π * (b l - b t) ≤ ((t - l : ℕ) : ℝ) * log L + log (b l / b t) + 2 * B := by
  obtain ⟨_, _, _, _, clock, _⟩ := h
  have hl := clock l (hlt.trans ht)
  have ht' := clock t ht
  have hbl := zero_lt_one.trans_le (hH.trans hl.1)
  have hbt := zero_lt_one.trans_le (hH.trans ht'.1)
  have hu := (abs_le.mp hl.2.2).2
  have hv := (abs_le.mp ht'.2.2).1
  norm_num [logLength] at hu hv
  rw [Nat.cast_sub hlt, log_div hbl.ne' hbt.ne']
  linarith only [hu, hv]

private theorem stiffness_ratio_le {L J l t : ℕ} {B H β : ℝ} {b G : ℕ → ℝ}
    (h : GapScaleControl 3 L J B H β b G) (hL : 1 ≤ (L : ℝ)) (hB : 0 ≤ B)
    (hH : 1 ≤ H) (hlt : l ≤ t) (ht : t ≤ J) :
    b l / b t ≤ 1 + (log L + 2 * B) * (((t - l : ℕ) : ℝ) + 1) := by
  have hbt : 1 ≤ b t := hH.trans (h.2.2.2.2.1 t ht).1
  have ht₀ := zero_lt_one.trans_le hbt
  have hlog : 0 ≤ log L := log_nonneg hL
  have hm : 0 ≤ ((t - l : ℕ) : ℝ) := Nat.cast_nonneg _
  have hbudget : 0 ≤ (log L + 2 * B) * (((t - l : ℕ) : ℝ) + 1) := by positivity
  by_cases horder : b t ≤ b l
  · have hratio : b l / b t - 1 ≤ b l - b t := by
      rw [← div_self ht₀.ne', ← sub_div]
      exact div_le_self (sub_nonneg.mpr horder) hbt
    have hlogratio := log_le_sub_one_of_pos (div_pos (ht₀.trans_le horder) ht₀)
    have hslope := mul_le_mul_of_nonneg_right
      (show (2 : ℝ) ≤ 2 * π by linarith [pi_gt_three]) (sub_nonneg.mpr horder)
    have hc := clock_difference_le h hH hlt ht
    linarith only [hratio, hlogratio, hslope, hc, hlog, mul_nonneg hB hm]
  · have hr : b l / b t ≤ 1 := (div_le_one ht₀).mpr (le_of_not_ge horder)
    exact hr.trans (le_add_of_nonneg_right hbudget)

private theorem gradient_ratio_le {L J l t : ℕ} {B H β : ℝ} {b G : ℕ → ℝ}
    (h : GapScaleControl 3 L J B H β b G) (hL : 0 < (L : ℝ)) (hB : 0 < B)
    (hH : 1 ≤ H) (hlt : l ≤ t) (ht : t ≤ J) :
    G l / G t ≤ B * (b l / b t) / (L : ℝ) ^ (2 * (t - l)) := by
  obtain ⟨_, _, _, _, clock, grad⟩ := h
  have hl := clock l (hlt.trans ht)
  have ht' := clock t ht
  have hbl := zero_lt_one.trans_le (hH.trans hl.1)
  have hbt := zero_lt_one.trans_le (hH.trans ht'.1)
  have hp : 0 < (L : ℝ) ^ (2 * (t - l)) := pow_pos hL _
  have hinv := one_div_le_one_div_of_le (div_pos (mul_pos hp (div_pos hbt hbl)) hB)
    (grad l t hlt ht).1
  calc
    _ ≤ B / ((L : ℝ) ^ (2 * (t - l)) * (b t / b l)) := by
      simpa only [one_div, inv_div] using hinv
    _ = _ := by field_simp

/-- A gradient-product ratio with an exponential weight in the stiffness difference. -/
theorem weighted_gradient_ratio_le {L J l t : ℕ} {B H β k : ℝ} {b G : ℕ → ℝ}
    (h : GapScaleControl 3 L J B H β b G) (hL : 1 ≤ (L : ℝ)) (hB : 0 < B)
    (hH : 1 ≤ H) (hk : 0 ≤ k) (hlt : l ≤ t) (ht : t ≤ J) :
    exp (2 * π * k * (b l - b t)) * (G l / G t) ≤
      (B * exp (2 * B * k)) * ((L : ℝ) ^ (k - 2)) ^ (t - l) *
        (1 + (log L + 2 * B) * (((t - l : ℕ) : ℝ) + 1)) ^ (k + 1) := by
  let m := t - l
  let r := b l / b t
  let A := 1 + (log L + 2 * B) * ((m : ℝ) + 1)
  have hL₀ := zero_lt_one.trans_le hL
  have hb (i : ℕ) (hi : i ≤ J) : 0 < b i :=
    zero_lt_one.trans_le (hH.trans (h.2.2.2.2.1 i hi).1)
  have hr : 0 < r := div_pos (hb l (hlt.trans ht)) (hb t ht)
  have hc := clock_difference_le h hH hlt ht
  change _ ≤ (m : ℝ) * log L + log r + 2 * B at hc
  have hexp : exp (2 * π * k * (b l - b t)) ≤
      exp (2 * B * k) * ((L : ℝ) ^ k) ^ m * r ^ k := by
    calc
      _ ≤ exp (k * ((m : ℝ) * log L + log r + 2 * B)) := by
        apply exp_le_exp.mpr
        calc
          _ = k * (2 * π * (b l - b t)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hc hk
      _ = _ := by
        rw [show k * ((m : ℝ) * log L + log r + 2 * B) =
          (m : ℝ) * (log L * k) + log r * k + 2 * B * k by ring]
        rw [exp_add, exp_add, exp_nat_mul, ← rpow_def_of_pos hL₀,
          ← rpow_def_of_pos hr]
        ring
  change _ ≤ (B * exp (2 * B * k)) * ((L : ℝ) ^ (k - 2)) ^ m * A ^ (k + 1)
  have hratio : r ≤ A := stiffness_ratio_le h hL hB.le hH hlt ht
  calc
    _ ≤ (exp (2 * B * k) * ((L : ℝ) ^ k) ^ m * r ^ k) *
        (B * r / (L : ℝ) ^ (2 * m)) := by
      apply mul_le_mul hexp (gradient_ratio_le h hL₀ hB hH hlt ht)
      · exact div_nonneg (h.2.2.2.2.1 l (hlt.trans ht)).2.1.le
          (h.2.2.2.2.1 t ht).2.1.le
      · positivity
    _ = (B * exp (2 * B * k)) * ((L : ℝ) ^ (k - 2)) ^ m * r ^ (k + 1) := by
      rw [rpow_add_one hr.ne', rpow_sub hL₀, rpow_ofNat, div_pow, pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow hr.le hratio (by positivity)) (by positivity)

end SigmaModel.GapInsertionProduct
