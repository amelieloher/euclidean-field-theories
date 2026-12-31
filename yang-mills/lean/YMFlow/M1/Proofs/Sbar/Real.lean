module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

/-- `(α^{1/2} / c)^i α^{-1-c} ≤ (1 + 1/c)^6 α²` for `α ≥ 1`, `i ≤ 6`. -/
theorem real_R1 {α c : ℝ} (hα : 1 ≤ α) (hc : 0 < c) (i : ℕ) (hi : i ≤ 6) :
    (α ^ (1 / 2 : ℝ) / c) ^ i * α ^ (-1 - c) ≤ (1 + 1 / c) ^ 6 * α ^ 2 := by
  have hα0 : 0 < α := by linarith
  have h1 : (α ^ (1 / 2 : ℝ)) ^ i ≤ α ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα0.le]
    have : (3 : ℕ) = ((3 : ℕ) : ℝ) := rfl
    rw [← Real.rpow_natCast α 3]
    refine Real.rpow_le_rpow_of_exponent_le hα ?_
    have : (i : ℝ) ≤ 6 := by exact_mod_cast hi
    push_cast
    linarith
  have h2 : α ^ (-1 - c) ≤ α⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hα (by linarith)
  have h3 : (1 / c) ^ i ≤ (1 + 1 / c) ^ 6 := by
    have h1c : 1 ≤ 1 + 1 / c := by have : 0 < 1 / c := by positivity
                                   linarith
    calc (1 / c) ^ i ≤ (1 + 1 / c) ^ i := by gcongr; linarith
      _ ≤ (1 + 1 / c) ^ 6 := pow_le_pow_right₀ h1c hi
  have h4 : (α ^ (1 / 2 : ℝ) / c) ^ i = (α ^ (1 / 2 : ℝ)) ^ i * (1 / c) ^ i := by
    rw [div_eq_mul_one_div, mul_pow]
  rw [h4]
  have h5 : 0 ≤ α ^ (-1 - c) := Real.rpow_nonneg hα0.le _
  calc (α ^ (1 / 2 : ℝ)) ^ i * (1 / c) ^ i * α ^ (-1 - c)
      ≤ α ^ 3 * (1 + 1 / c) ^ 6 * α⁻¹ := by
        gcongr
    _ = (1 + 1 / c) ^ 6 * α ^ 2 := by
        field_simp

/-- `(2+v) u - c u³` is bounded above for `u ≥ 0`. -/
theorem real_R2 {c v : ℝ} (hc : 0 < c) (hv : 0 < v) (u : ℝ) (hu : 0 ≤ u) :
    (2 + v) * u - c * u ^ 3 ≤ (2 + v) * max 1 ((2 + v) / c) := by
  set u0 := max 1 ((2 + v) / c) with hu0
  have h1 : 1 ≤ u0 := le_max_left _ _
  have h2 : (2 + v) ≤ c * u0 := by
    have : (2 + v) / c ≤ u0 := le_max_right _ _
    rwa [div_le_iff₀ hc, mul_comm] at this
  by_cases h : u ≤ u0
  · nlinarith [pow_nonneg hu 3, mul_nonneg hc.le (pow_nonneg hu 3)]
  · push Not at h
    have h3 : (2 + v) ≤ c * u := by nlinarith
    nlinarith [mul_nonneg hu hu, mul_nonneg hc.le (mul_nonneg hu hu)]

theorem real_R3 {α c v : ℝ} (hα : 1 ≤ α) (hc : 0 < c) (hv : 0 < v) :
    α ^ 2 * Real.exp (-(c * Real.log α ^ 3)) ≤
      Real.exp ((2 + v) * max 1 ((2 + v) / c)) * α ^ (-v) := by
  have hα0 : 0 < α := by linarith
  have hu : 0 ≤ Real.log α := Real.log_nonneg hα
  have e1 : α ^ 2 = Real.exp (2 * Real.log α) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hα0]
    push_cast
    ring_nf
  have e2 : α ^ (-v) = Real.exp (-v * Real.log α) := by
    rw [Real.rpow_def_of_pos hα0]
    ring_nf
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := real_R2 hc hv (Real.log α) hu
  nlinarith

theorem real_R4 {α A v : ℝ} (hα : 1 ≤ α) (hαA : α ≤ A) (hv : 0 < v) :
    α ^ 2 ≤ A ^ (2 + v) * α ^ (-v) := by
  have hα0 : 0 < α := by linarith
  have h1 : α ^ (2 + v) ≤ A ^ (2 + v) := Real.rpow_le_rpow hα0.le hαA (by linarith)
  have h2 : α ^ (2 : ℕ) = α ^ (2 + v) * α ^ (-v) := by
    rw [← Real.rpow_add hα0]
    simp
  rw [h2]
  gcongr

end YMFlow.M1.Sbar

namespace YMFlow.M1.Sbar

/-- The threshold from which `10 (log α)^5 < exp((α/2 - s)/κ)`. -/
theorem real_A0 (s κ : ℝ) (hκ : 0 < κ) :
    ∃ A0 : ℝ, 3 ≤ A0 ∧ ∀ α : ℝ, A0 ≤ α → 10 * Real.log α ^ 5 < Real.exp ((α / 2 - s) / κ) := by
  refine ⟨max 3 (max (4 * |s|) (7201 * (4 * κ) ^ 6)), le_max_left _ _, fun α hα => ?_⟩
  have h3 : 3 ≤ α := le_trans (le_max_left _ _) hα
  have h4 : 4 * |s| ≤ α := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hα
  have h5 : 7201 * (4 * κ) ^ 6 ≤ α := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hα
  have hα0 : 0 < α := by linarith
  have hs : s ≤ |s| := le_abs_self s
  have hy : α / (4 * κ) ≤ (α / 2 - s) / κ := by
    rw [div_le_div_iff₀ (by positivity) hκ]
    nlinarith
  have hy0 : 0 ≤ α / (4 * κ) := by positivity
  have h6 := Real.pow_div_factorial_le_exp (α / (4 * κ)) hy0 6
  have h7 : Real.exp (α / (4 * κ)) ≤ Real.exp ((α / 2 - s) / κ) := Real.exp_le_exp.2 hy
  have h8 : Real.log α ≤ α := Real.log_le_self hα0.le
  have h9 : Real.log α ^ 5 ≤ α ^ 5 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h8 5
  have h10 : (α / (4 * κ)) ^ 6 / (Nat.factorial 6 : ℝ) = α ^ 6 / (720 * (4 * κ) ^ 6) := by
    rw [div_pow]
    simp [Nat.factorial]
    field_simp
  rw [h10] at h6
  have hk4 : 0 < (4 * κ) ^ 6 := by positivity
  have h11 : 10 * α ^ 5 < α ^ 6 / (720 * (4 * κ) ^ 6) := by
    rw [lt_div_iff₀ (by positivity)]
    have : 7201 * (4 * κ) ^ 6 ≤ α := h5
    have h12 : 0 < α ^ 5 := by positivity
    calc 10 * α ^ 5 * (720 * (4 * κ) ^ 6) = α ^ 5 * (7200 * (4 * κ) ^ 6) := by ring
      _ < α ^ 5 * α := by gcongr; linarith
      _ = α ^ 6 := by ring
  linarith

end YMFlow.M1.Sbar
