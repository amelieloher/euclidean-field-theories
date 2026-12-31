module

public import Phi44Eps.Defs.P1a.Scaling
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The rate at late lengths, and the degree

Paper `paper/phi44eps.tex`, lines 4186 and 4203–4206: `R ≥ R_g ≥ ε⁻⁴`, "Since `R⁻¹ ≤ 𝓔_R`" (`late_bounds`), and "Let `n` be the smallest integer with `2⁻ⁿ ≤ 𝓔_R`" (`exists_degree`; an integer
`n ≥ 1` with `1 + n ≤ 3(1 + log(1/𝓔_R))` is enough).
-/

public section

open scoped ENNReal

namespace Phi44Eps.Proofs.PointRate

theorem late_bounds {ε c₁ Rstar R : ℝ} {g : ℝ≥0∞} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hc : 0 < c₁) (hc1 : c₁ * ε ≤ 1) (hRs : 1 ≤ Rstar) (hR : lateLength Rstar ε g ≤ R) :
    ε⁻¹ ≤ R ∧ 0 < lateError c₁ Rstar ε g R ∧ lateError c₁ Rstar ε g R ≤ 1 ∧ R⁻¹ ≤ lateError c₁ Rstar ε g R := by
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 (by linarith)
  have hlen : ε⁻¹ ^ 4 ≤ lateLength Rstar ε g := by
    have h1 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [one_div]; exact hinv)
    have h2 : 0 ≤ Real.posLog (ε / (min g 1).toReal) := Real.posLog_nonneg
    have h3 : 4 ≤ 3 / ε := by rw [le_div_iff₀ hε]; linarith
    have h4 : ε⁻¹ ^ 4 = Real.exp (4 * Real.log (1 / ε)) := by
      rw [show (4 : ℝ) * Real.log (1 / ε) = ((4 : ℕ) : ℝ) * Real.log (1 / ε) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity), one_div]
    rw [lateLength, lateLengthWith, h4]
    refine (Real.exp_le_exp.2 ?_).trans (le_mul_of_one_le_left (Real.exp_pos _).le hRs)
    exact (mul_le_mul_of_nonneg_right h3 h1).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  set S := lateLength Rstar ε g with hS
  have hS0 : 0 < S := (by positivity : 0 < ε⁻¹ ^ 4).trans_le hlen
  have hR0 : 0 < R := hS0.trans_le hR
  have hq : 1 ≤ R / S := (one_le_div hS0).2 hR
  have hϖ0 : 0 ≤ rateExp c₁ ε := by unfold rateExp; nlinarith
  have hϖ1 : rateExp c₁ ε ≤ 1 := by unfold rateExp; nlinarith [mul_pos hc (pow_pos hε 2)]
  have hp : 0 < (R / S) ^ (-rateExp c₁ ε) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨(le_self_pow₀ hinv (by norm_num)).trans (hlen.trans hR), mul_pos (by positivity) hp, ?_, ?_⟩
  · have h1 : (R / S) ^ (-rateExp c₁ ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq (by linarith)
    have h2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le (by linarith)
    exact (mul_le_of_le_one_left hp.le h2).trans h1
  · have h1 : (R / S)⁻¹ ≤ (R / S) ^ (-rateExp c₁ ε) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)
    have h2 : S⁻¹ ≤ ε ^ 2 := by
      have h3 : S⁻¹ ≤ (ε⁻¹ ^ 4)⁻¹ := inv_anti₀ (by positivity) hlen
      rw [← inv_pow, inv_inv] at h3
      exact h3.trans (pow_le_pow_of_le_one hε.le (by linarith) (by norm_num))
    calc R⁻¹ = S⁻¹ * (R / S)⁻¹ := by field_simp
      _ ≤ ε ^ 2 * (R / S) ^ (-rateExp c₁ ε) := by gcongr

theorem exists_degree {E : ℝ} (hE : 0 < E) (hE1 : E ≤ 1) : ∃ n : ℕ, 1 ≤ n ∧ (1 / 2 : ℝ) ^ n ≤ E ∧ (1 + n : ℝ) ≤ 3 * (1 + Real.log (1 / E)) := by
  have hL : 0 ≤ Real.log (1 / E) := Real.log_nonneg ((one_le_div hE).2 hE1)
  refine ⟨⌈2 * Real.log (1 / E)⌉₊ + 1, by omega, ?_, ?_⟩
  · have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by linarith [Real.add_one_le_exp (-(1 / 2) : ℝ)]
    calc (1 / 2 : ℝ) ^ (⌈2 * Real.log (1 / E)⌉₊ + 1) ≤ (1 / 2 : ℝ) ^ ⌈2 * Real.log (1 / E)⌉₊ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ Real.exp (-(1 / 2)) ^ ⌈2 * Real.log (1 / E)⌉₊ := by gcongr
      _ = Real.exp (⌈2 * Real.log (1 / E)⌉₊ * (-(1 / 2))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-Real.log (1 / E)) := Real.exp_le_exp.2 (by linarith [Nat.le_ceil (2 * Real.log (1 / E))])
      _ = E := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hE]
  · push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.log (1 / E))]

/-- The last step (lines 4207–4209): the division by `R^{3-α} A⁻¹(x)`. -/
theorem abs_div_sub_le {a b κ A c D D' δ : ℝ} (hc : 0 < c) (hκ : c ≤ κ) (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (ha : |a - A * κ| ≤ D * δ) (hb : |b - κ| ≤ D') (hD' : D' ≤ c / 2) (hD : D' ≤ δ * D) :
    0 < b ∧ |a / b - A| ≤ 4 / c * D * δ := by
  have h1 := (abs_le.1 hb).1
  have hb0 : c / 2 ≤ b := by linarith
  have hb1 : 0 < b := by linarith
  refine ⟨hb1, ?_⟩
  have e : a / b - A = (a - A * b) / b := by field_simp
  have h2 : |a - A * b| ≤ 2 * (D * δ) := by
    have h3 : |A * κ - A * b| ≤ D' := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hA0, abs_sub_comm]
      exact (mul_le_of_le_one_left (abs_nonneg _) hA1).trans hb
    have h4 := abs_sub_le a (A * κ) (A * b)
    linarith
  rw [e, abs_div, abs_of_pos hb1, div_le_iff₀ hb1]
  have h5 : 0 ≤ D * δ := (abs_nonneg _).trans ha
  calc |a - A * b| ≤ 2 * (D * δ) := h2
    _ = 4 / c * D * δ * (c / 2) := by field_simp; ring
    _ ≤ 4 / c * D * δ * b := by
        refine mul_le_mul_of_nonneg_left hb0 ?_
        rw [mul_assoc]
        positivity

end Phi44Eps.Proofs.PointRate
