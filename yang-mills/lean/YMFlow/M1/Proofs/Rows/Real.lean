module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
import YMFlow.Lib.Misc.Misc04

/-!
# Real estimates for the rows of `E` (Statement 5.6)

With `τ ≥ c α^{-1/2}`, `α ≥ 3`, `0 < c ≤ 1`: `A (τ⁻¹ + τ⁻²) α^{-1-c} ≤ C α` where
`A = 9! e^u u^{-9}`, `u = c/(log α)²`, and `τ⁻ʲ α^{-1-c} ≤ C α²` for `j ≤ 6`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Rows

/-- The constant of the rows of `E`. -/
def Econst (c : ℝ) : ℝ := (9).factorial * 3 * (18).factorial * 2 / c ^ 11

theorem Econst_eq {c : ℝ} (hc : 0 < c) (α : ℝ) :
    (9).factorial * 3 * ((18).factorial * α) / c ^ 9 * (2 / c ^ 2) = Econst c * α := by
  unfold Econst
  field_simp

theorem one_add_pow_le {u : ℝ} (hu : 0 < u) (D : ℝ) (hD : 0 ≤ D) (n : ℕ) :
    (1 + D) ^ n ≤ (n).factorial * Real.exp u / u ^ n * Real.exp (u * D) := by
  have h4 : (u * (1 + D)) ^ n / (n).factorial ≤ Real.exp (u * (1 + D)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) _
  have hc4 : 0 < u ^ n := pow_pos hu _
  have hf : (0 : ℝ) < (n).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h6 : (1 + D) ^ n ≤ (n).factorial * Real.exp (u * (1 + D)) / u ^ n := by
    rw [le_div_iff₀ hc4]
    rw [div_le_iff₀ hf, mul_pow] at h4
    linarith
  have h7 : Real.exp (u * (1 + D)) = Real.exp u * Real.exp (u * D) := by
    rw [← Real.exp_add]
    ring_nf
  calc _ ≤ _ := h6
    _ = _ := by rw [h7]; ring

theorem tau_lower {c α τ : ℝ} (hc : 0 < c) (hα : 3 ≤ α)
    (hτ : c ≤ τ * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2))) :
    0 < τ ∧ c / Real.sqrt α ≤ τ := by
  rw [← Real.sqrt_eq_rpow] at hτ
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.2 (by linarith)
  have he : Real.exp (-(Real.log (Real.log α) ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := sq_nonneg (Real.log (Real.log α))
    linarith
  have he0 := Real.exp_pos (-(Real.log (Real.log α) ^ 2))
  have hpos : 0 < τ * Real.sqrt α * Real.exp (-(Real.log (Real.log α) ^ 2)) := lt_of_lt_of_le hc hτ
  have hτ0 : 0 < τ := by
    by_contra h
    rw [not_lt] at h
    have : τ * Real.sqrt α * Real.exp (-(Real.log (Real.log α) ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hs.le) he0.le
    linarith
  refine ⟨hτ0, ?_⟩
  rw [div_le_iff₀ hs]
  have : τ * Real.sqrt α * Real.exp (-(Real.log (Real.log α) ^ 2)) ≤ τ * Real.sqrt α :=
    mul_le_of_le_one_right (by positivity) he
  linarith

/-- `τ⁻¹ ≤ √α / c` and the rest of the real bounds. -/
theorem E_real {c α τ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hα : 3 ≤ α)
    (hτ : c ≤ τ * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2))) :
    (9).factorial * Real.exp (c / Real.log α ^ 2) / (c / Real.log α ^ 2) ^ 9 *
        (τ⁻¹ + τ⁻¹ ^ 2) * α ^ (-1 - c) ≤ Econst c * α ∧
      ∀ j : ℕ, j ≤ 6 → τ⁻¹ ^ j * α ^ (-1 - c) ≤ Econst c * α ^ 2 := by
  obtain ⟨hτ0, hτs⟩ := tau_lower hc hα hτ
  set s := Real.sqrt α with hs_def
  have hs1 : 1 ≤ s := by rw [hs_def, Real.one_le_sqrt]; linarith
  have hs2 : s ^ 2 = α := Real.sq_sqrt (by linarith)
  have hα0 : 0 < α := by linarith
  have ht : τ⁻¹ ≤ s / c := by
    have := inv_anti₀ (div_pos hc (by linarith)) hτs
    rwa [inv_div] at this
  have ht0 : 0 < τ⁻¹ := inv_pos.2 hτ0
  have hαc : α ^ (-1 - c) ≤ α⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hαc0 : 0 ≤ α ^ (-1 - c) := Real.rpow_nonneg hα0.le _
  have hEc : 1 / c ^ 6 ≤ Econst c := by
    unfold Econst
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : c ^ 11 ≤ c ^ 6 := pow_le_pow_of_le_one hc.le hc1 (by norm_num)
    have h2 : (1 : ℝ) ≤ (9).factorial * 3 * (18).factorial * 2 := by
      have : (1 : ℝ) ≤ (9).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
      have h3 : (1 : ℝ) ≤ (18).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
      nlinarith
    nlinarith [pow_pos hc 6, pow_pos hc 11]
  constructor
  · -- the first bound
    set lam := Real.log α with hlam
    have hlam1 : 1 < lam := lt_of_lt_of_le Lib.Misc.one_lt_log_three (Real.log_le_log (by norm_num) hα)
    have hlam2 : 1 ≤ lam ^ 2 := by nlinarith
    have hu0 : 0 < c / lam ^ 2 := by positivity
    have hu1 : c / lam ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hexp : Real.exp (c / lam ^ 2) ≤ 3 := by
      calc Real.exp (c / lam ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.2 hu1
        _ ≤ 3 := Real.exp_one_lt_three.le
    have hlam18 : lam ^ 18 ≤ (18).factorial * α := by
      have h := Real.pow_div_factorial_le_exp lam (by linarith) 18
      rw [hlam, Real.exp_log hα0] at h
      have hf : (0 : ℝ) < (18).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
      rw [div_le_iff₀ hf] at h
      linarith
    have hA : (9).factorial * Real.exp (c / lam ^ 2) / (c / lam ^ 2) ^ 9 ≤
        (9).factorial * 3 * ((18).factorial * α) / c ^ 9 := by
      have : (c / lam ^ 2) ^ 9 = c ^ 9 / lam ^ 18 := by
        rw [div_pow, ← pow_mul]
      rw [this, div_div_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hlam18 (by positivity)
        (by positivity)
    have hts : (τ⁻¹ + τ⁻¹ ^ 2) * α ^ (-1 - c) ≤ 2 / c ^ 2 := by
      have h1 : τ⁻¹ ≤ s ^ 2 / c := ht.trans (by gcongr; nlinarith)
      have h2 : τ⁻¹ ^ 2 ≤ s ^ 2 / c ^ 2 := by
        rw [← div_pow] at *
        calc τ⁻¹ ^ 2 ≤ (s / c) ^ 2 := pow_le_pow_left₀ ht0.le ht 2
          _ = _ := by rw [div_pow]
      have h3 : (τ⁻¹ + τ⁻¹ ^ 2) * α ^ (-1 - c) ≤ (s ^ 2 / c + s ^ 2 / c ^ 2) * α⁻¹ := by
        gcongr
      rw [hs2] at h3
      refine h3.trans ?_
      have : (α / c + α / c ^ 2) * α⁻¹ = 1 / c + 1 / c ^ 2 := by
        field_simp
      rw [this]
      have : 1 / c ≤ 1 / c ^ 2 := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      linarith [show 2 / c ^ 2 = 1 / c ^ 2 + 1 / c ^ 2 by ring]
    rw [← Econst_eq hc α, mul_assoc]
    exact mul_le_mul hA hts (by positivity) (by positivity)
  · intro j hj
    have h1 : τ⁻¹ ^ j ≤ (s / c) ^ 6 := by
      have hsc : 1 ≤ s / c := by rw [le_div_iff₀ hc]; linarith
      calc τ⁻¹ ^ j ≤ (s / c) ^ j := pow_le_pow_left₀ ht0.le ht j
        _ ≤ _ := pow_le_pow_right₀ hsc hj
    have h2 : τ⁻¹ ^ j * α ^ (-1 - c) ≤ (s / c) ^ 6 * α⁻¹ := by gcongr
    refine h2.trans ?_
    have : (s / c) ^ 6 * α⁻¹ = α ^ 2 / c ^ 6 := by
      rw [div_pow, show s ^ 6 = (s ^ 2) ^ 3 by ring, hs2]
      field_simp
    rw [this]
    calc α ^ 2 / c ^ 6 = 1 / c ^ 6 * α ^ 2 := by ring
      _ ≤ _ := by gcongr

end YMFlow.M1.Rows
