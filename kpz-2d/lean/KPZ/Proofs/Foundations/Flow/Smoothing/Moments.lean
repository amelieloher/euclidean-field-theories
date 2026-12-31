module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Moments of the smoothing and contraction bounds

Polynomial moments of the kernel bound become exponential moments of its
logarithm. A first-moment bound gives a uniform positive lower bound on
the expected common fraction of two normalized rows.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Smoothing

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {B : Ω → ℝ}

theorem one_sub_inv_four_mem (b : ℝ) (hb : 1 ≤ b) : 1 - (b ^ 4)⁻¹ ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hb)),
    sub_le_self _ (by positivity)⟩

/-- A lower bound on the mean common fraction using the first moment of the kernel bound. -/
theorem integral_contraction_le [IsProbabilityMeasure P] (hB : Measurable B) (hB₁ : ∀ ω, 1 ≤ B ω) (C : ℝ)
    (hC : ∫⁻ ω, ENNReal.ofReal (B ω) ∂P ≤ ENNReal.ofReal C) :
    (∫ ω, 1 - (B ω ^ 4)⁻¹ ∂P) ≤ 1 - ((2 * max 1 C) ^ 4)⁻¹ / 2 := by
  let T := 2 * max 1 C
  have hT : 0 < T := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  have hbn : ∀ ω, 0 ≤ B ω := fun ω => zero_le_one.trans (hB₁ ω)
  have hi : Integrable B P := ⟨hB.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hbn)).2 (hC.trans_lt ENNReal.ofReal_lt_top)⟩
  have hmean : (∫ ω, B ω ∂P) ≤ max 1 C := by
    have h := hC.trans (ENNReal.ofReal_le_ofReal (le_max_right 1 C))
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hbn),
      ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans (le_max_left _ _))] at h
    exact h
  let e (ω : Ω) : ℝ := (B ω ^ 4)⁻¹
  have he (ω : Ω) : 0 ≤ e ω := by positivity
  have he₁ (ω : Ω) : e ω ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (hB₁ ω))
  have hei : Integrable e P :=
    (integrable_const (1 : ℝ)).mono' (hB.pow_const 4).inv.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (he ω)]; exact he₁ ω)
  have hminor (ω : Ω) : (T ^ 4)⁻¹ * (1 - T⁻¹ * B ω) ≤ e ω := by
    by_cases h : B ω ≤ T
    · have hpow : B ω ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ (hbn ω) h 4
      exact (mul_le_of_le_one_right (by positivity)
        (sub_le_self 1 (mul_nonneg (inv_nonneg.mpr hT.le) (hbn ω)))).trans
        (inv_anti₀ (pow_pos (zero_lt_one.trans_le (hB₁ ω)) 4) hpow)
    · have h' : 1 ≤ T⁻¹ * B ω := by
        rw [← div_eq_inv_mul]
        exact (one_le_div hT).2 (le_of_not_ge h)
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h')).trans (he ω)
  have hb := integral_mono (((integrable_const (1 : ℝ)).sub (hi.const_mul T⁻¹)).const_mul
    (T ^ 4)⁻¹) hei hminor
  simp only [Pi.sub_apply] at hb
  rw [integral_const_mul, integral_sub (integrable_const (1 : ℝ)) (hi.const_mul T⁻¹),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hb
  have hs : T⁻¹ * (∫ ω, B ω ∂P) ≤ 1 / 2 := by
    rw [← div_eq_inv_mul, div_le_iff₀ hT]
    dsimp only [T]
    linarith only [hmean]
  have hfinal := (mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - T⁻¹ * ∫ ω, B ω ∂P
    by linarith only [hs]) (inv_nonneg.mpr (pow_nonneg hT.le 4))).trans hb
  change (∫ ω, 1 - e ω ∂P) ≤ 1 - (T ^ 4)⁻¹ / 2
  rw [integral_sub (integrable_const (1 : ℝ)) hei, integral_const, probReal_univ, one_smul]
  linarith only [hfinal]

/-- Passing from powers of the kernel bound to exponential moments for a height bound. -/
theorem lintegral_exp_log_le (hB : Measurable B) (hB₁ : ∀ ω, 1 ≤ B ω) (C : ℕ → ℝ)
    (hC : ∀ p : ℕ, ∫⁻ ω, ENNReal.ofReal (B ω) ^ p ∂P ≤ ENNReal.ofReal (C p))
    (a : ℝ) (N p : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp ((p : ℝ) * (a + (N : ℝ) * Real.log (B ω)))) ∂P) ≤
      ENNReal.ofReal (Real.exp (p * a) * max 0 (C (p * N))) := by
  have he (ω : Ω) : Real.exp ((p : ℝ) * (a + (N : ℝ) * Real.log (B ω))) =
      Real.exp (p * a) * B ω ^ (p * N) := by
    rw [mul_add, ← mul_assoc, ← Nat.cast_mul, Real.exp_add, Real.exp_nat_mul (Real.log (B ω)),
      Real.exp_log (zero_lt_one.trans_le (hB₁ ω))]
  have hp (ω : Ω) : ENNReal.ofReal (B ω ^ (p * N)) =
      ENNReal.ofReal (B ω) ^ (p * N) := ENNReal.ofReal_pow (zero_le_one.trans (hB₁ ω)) _
  simp_rw [he, ENNReal.ofReal_mul (Real.exp_pos _).le, hp]
  rw [lintegral_const_mul _ ((hB.ennreal_ofReal).pow_const _)]
  exact mul_le_mul' le_rfl ((hC _).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))

end KPZ.Foundations.Smoothing
