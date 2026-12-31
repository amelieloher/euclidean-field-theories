module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Bmoments: the real inequalities (note:1826, "which exceeds `4bR_Y` for large `β`")
-/

public section

namespace YMFlow.M1.Bmoments

/-- The side bound: `exp(aβ) > 4 b ⌈(log β')^6⌉` for `1 ≤ β' ≤ β` and `β` large. -/
theorem radius_lt_exp {a b β β' : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hβ : 40321 * b / a ^ 7 + 1 ≤ β)
    (hβ' : β' ≤ β) (h1 : 1 ≤ β') : 4 * b * (⌈Real.log β' ^ 6⌉₊ : ℝ) < Real.exp (a * β) := by
  have hL0 : 0 ≤ Real.log β' := Real.log_nonneg h1
  have hb0 : 0 < b := by linarith
  have hβ1 : 1 ≤ β := by
    have : 0 ≤ 40321 * b / a ^ 7 := by positivity
    linarith
  have hlog : Real.log β' ≤ β := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < β')
    linarith
  have hR : (⌈Real.log β' ^ 6⌉₊ : ℝ) < Real.log β' ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h6 : Real.log β' ^ 6 ≤ β ^ 6 := pow_le_pow_left₀ hL0 hlog 6
  have h7 : 1 ≤ β ^ 6 := one_le_pow₀ hβ1
  have hk : 40321 * b ≤ a ^ 7 * β := by
    have : 40321 * b / a ^ 7 ≤ β := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hexp := Real.pow_div_factorial_le_exp (a * β) (by positivity) 7
  have hf : ((7 : ℕ).factorial : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [hf] at hexp
  have hb6 : 0 < b * β ^ 6 := by positivity
  calc 4 * b * (⌈Real.log β' ^ 6⌉₊ : ℝ) < 4 * b * (2 * β ^ 6) := by
        apply mul_lt_mul_of_pos_left _ (by positivity); linarith
    _ ≤ (a * β) ^ 7 / 5040 := by
        rw [mul_pow, le_div_iff₀ (by norm_num)]
        have : (a ^ 7 * β ^ 7) = (a ^ 7 * β) * β ^ 6 := by ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_right hk (by positivity : (0 : ℝ) ≤ β ^ 6)]
    _ ≤ _ := hexp

end YMFlow.M1.Bmoments
