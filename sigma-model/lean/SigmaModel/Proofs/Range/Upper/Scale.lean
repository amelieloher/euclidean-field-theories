module

public import SigmaModel.Statements.Range.Upper

/-! RelaxRangeScale, P2:L6547–6549. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

theorem RelaxRangeScale.proof : RelaxRangeScale.Stmt := by
  intro d c C hd hd1 hc hC
  set M := max √2 (√d)⁻¹ with hM
  have hsd : 0 < √d := Real.sqrt_pos.2 hd
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c / (2 * M), max (2 * C) ((√d)⁻¹ * √(C / c)), by positivity, by positivity, ?_⟩
  intro n hn β z hβ hz hzβ g ell ξ
  have hβ0 : 0 < β := by linarith
  have hn2 : (1 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hr1 : 1 ≤ rBeta n β := by
    unfold rBeta logLength
    rw [Real.one_le_exp_iff]
    refine div_nonneg ?_ (by linarith)
    have := Real.log_le_sub_one_of_pos hβ0
    have := Real.pi_gt_three
    nlinarith
  have hr0 : 0 < rBeta n β := by linarith
  set ρ := rBeta n β ^ (-2 : ℤ) with hρ
  have hρe : ρ = (rBeta n β ^ 2)⁻¹ := by rw [hρ, zpow_neg]; rfl
  have hρ0 : 0 < ρ := by rw [hρe]; positivity
  have hρ1 : ρ ≤ 1 := by rw [hρe]; exact inv_le_one_of_one_le₀ (by nlinarith)
  have hge : g = d * β * ρ := by
    change d / tBeta n β = _; unfold tBeta; rw [hρe]; field_simp
  have hg0 : 0 < g := by rw [hge]; positivity
  have hzβ' : z / β ≤ 1 := by rw [div_le_one hβ0]; exact hzβ
  have hzβ0 : 0 ≤ z / β := by positivity
  set q := ρ + z / β with hq
  have hq0 : 0 < q := by positivity
  have hξ : ξ = (√q)⁻¹ := rfl
  have hξ0 : 0 < ξ := by rw [hξ]; positivity
  have hξ2 : β / ξ ^ 2 = β * ρ + z := by
    rw [hξ, inv_pow, Real.sq_sqrt hq0.le, div_inv_eq_mul, hq]; field_simp
  have hh : g + z ≤ β / ξ ^ 2 := by
    rw [hξ2, hge]; nlinarith [mul_pos hβ0 hρ0]
  have hh' : d * (β / ξ ^ 2) ≤ g + z := by
    rw [hξ2, hge]; nlinarith
  have hgz : 0 < g + z := by linarith
  have hell0 : 1 ≤ ell := le_max_left _ _
  have hellξ : ell ≤ M * ξ := by
    refine max_le ?_ ?_
    · have h1 : √q ≤ √2 := Real.sqrt_le_sqrt (by linarith)
      have h2 : 1 ≤ √2 * ξ := by
        rw [hξ, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hq0)]; linarith
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hξ0.le)
    · have h1 : β / (g + z) ≤ ((√d)⁻¹ * ξ) ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hd.le, div_le_iff₀ hgz]
        calc β = d⁻¹ * ξ ^ 2 * (d * (β / ξ ^ 2)) := by field_simp
          _ ≤ _ := by gcongr
      calc √(β / (g + z)) ≤ √(((√d)⁻¹ * ξ) ^ 2) := Real.sqrt_le_sqrt h1
        _ = (√d)⁻¹ * ξ := Real.sqrt_sq (by positivity)
        _ ≤ M * ξ := by gcongr; exact le_max_right _ _
  have hexp : ∀ s : ℝ, 0 ≤ s →
      Real.exp (-(c * s / (2 * ell))) ≤ Real.exp (-(c / (2 * M) * s / ξ)) := by
    intro s hs
    rw [Real.exp_le_exp, neg_le_neg_iff]
    calc c / (2 * M) * s / ξ = c * s / (2 * (M * ξ)) := by field_simp
      _ ≤ _ := by gcongr
  refine ⟨hg0, ?_, hξ0, ?_, ?_, ?_⟩
  · rw [hge]; nlinarith [mul_le_mul hd1 hρ1 hρ0.le zero_le_one]
  · rw [hξ2]; nlinarith [mul_pos hβ0 hρ0]
  · intro s hs f m hf hm h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _) (hexp s hs)
      (Real.exp_nonneg _) (by positivity)) hf)
  · intro s hs f m hf hm h
    have h1 : √β / ξ ≤ (√d)⁻¹ * √(g + z) := by
      have : (√β / ξ) = √(β / ξ ^ 2) := by rw [Real.sqrt_div hβ0.le, Real.sqrt_sq hξ0.le]
      rw [this, inv_mul_eq_div, le_div_iff₀ hsd, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc √β / ξ * m ≤ (√d)⁻¹ * √(g + z) * m := by gcongr
      _ = (√d)⁻¹ * (√(g + z) * m) := by ring
      _ ≤ (√d)⁻¹ * (√(C / c) * Real.exp (-(c * s / (2 * ell))) * f) := by gcongr
      _ = (√d)⁻¹ * √(C / c) * Real.exp (-(c * s / (2 * ell))) * f := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) (hexp s hs)
          (Real.exp_nonneg _) (by positivity)) hf

end SigmaModel
