module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Conditional moment and Cauchy–Schwarz bounds for the replacement of the
two future factors in the proof of Lemma 6.7. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Futures

section Moments

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

public theorem realPower_secondMoment {μ : Measure A} [IsProbabilityMeasure μ]
    {Y : A → ℝ} (hY : Measurable Y) {C : ℝ} (hC : 1 ≤ C) (r : ℕ)
    (h : eLpNorm Y (ENNReal.ofReal (max 1 (2*(r:ℝ)))) μ ≤ ENNReal.ofReal C) :
    (∫⁻ a, ENNReal.ofReal |Y a ^ r| ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (C^r) ^ (2 : ℕ) := by
  by_cases hr : r = 0
  · subst r
    simp
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr
  rw [max_eq_right (by linarith : (1 : ℝ) ≤ 2*(r:ℝ))] at h
  have hp : (0 : ℝ) < 2*(r:ℝ) := by positivity
  have hnorm := eLpNorm_eq_lintegral_rpow_enorm_toReal
    (μ := μ) (p := ENNReal.ofReal (2*(r:ℝ))) (f := Y)
    (by simpa using hp.ne') ENNReal.ofReal_ne_top hY.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp.le] at hnorm
  have hpow := ENNReal.rpow_le_rpow h hp.le
  rw [hnorm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hpow
  have he (y : ℝ) : ENNReal.ofReal |y ^ r| ^ (2 : ℕ) = ‖y‖ₑ ^ (2*(r:ℝ)) := by
    rw [abs_pow, ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    rw [mul_comm]
  simp_rw [he]
  refine hpow.trans_eq ?_
  rw [← ENNReal.rpow_natCast, ENNReal.ofReal_pow (zero_le_one.trans hC),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  rw [mul_comm]

public theorem lintegral_cauchySchwarz (μ : Measure A) {f g : A → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ a, f a * g a ∂μ) ≤
      (∫⁻ a, f a ^ (2 : ℕ) ∂μ) ^ (1 / (2 : ℝ)) *
      (∫⁻ a, g a ^ (2 : ℕ) ∂μ) ^ (1 / (2 : ℝ)) := by
  have h : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  simpa only [Pi.mul_apply, ENNReal.rpow_ofNat] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ h hf.aemeasurable hg.aemeasurable

public theorem conditional_firstMoment_bound (μ : Measure A) (P : Measure B) [IsFiniteMeasure μ]
    [IsProbabilityMeasure P] {F : A × B → ℝ≥0∞} (hF : Measurable F) {C : ℝ≥0∞}
    (h : (∫⁻ z, F z ^ (2 : ℕ) ∂μ.prod P) ≤ C ^ (2 : ℕ)) :
    (∫⁻ a, (∫⁻ b, F (a,b) ∂P) ^ (2 : ℕ) ∂μ) ≤ C ^ (2 : ℕ) := by
  refine le_trans ?_ h
  rw [lintegral_prod _ (hF.pow_const 2).aemeasurable]
  apply lintegral_mono
  intro a
  have hp := lintegral_cauchySchwarz P (hF.comp ((measurable_const (a := a)).prodMk measurable_id))
    (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [mul_one, one_pow, lintegral_const, measure_univ, ENNReal.one_rpow] at hp
  change (∫⁻ b, F (a,b) ∂P) ^ (2 : ℕ) ≤ ∫⁻ y, F (a,y) ^ (2 : ℕ) ∂P
  rw [← ENNReal.rpow_natCast]
  refine (ENNReal.rpow_le_rpow hp (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [← ENNReal.rpow_mul, show 1 / (2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  rfl

public theorem firstMoment_integrable (μ : Measure A) [IsProbabilityMeasure μ]
    {f : A → ℝ} (hf : Measurable f) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : (∫⁻ a, ENNReal.ofReal |f a| ^ (2 : ℕ) ∂μ) ≤ C ^ (2 : ℕ)) :
    Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  have hcs := lintegral_cauchySchwarz μ (continuous_abs.measurable.comp hf).ennreal_ofReal (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [mul_one, one_pow, lintegral_const, measure_univ, ENNReal.one_rpow] at hcs
  change (∫⁻ a, ‖f a‖ₑ ∂μ) < ⊤
  simp_rw [Real.enorm_eq_ofReal_abs]
  exact (hcs.trans (ENNReal.rpow_le_rpow h (by norm_num))).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.pow_ne_top hC))

end Moments
end KPZ.Futures
