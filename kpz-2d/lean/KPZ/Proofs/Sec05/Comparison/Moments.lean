module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Moment bounds on exceptional events

Cauchy–Schwarz bounds the contribution from each exceptional event.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Comparison

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- A second moment controls the integral over a measurable event. -/
public theorem lintegral_restrict_le_secondMoment {f : E → ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) {S : Set E} (hS : MeasurableSet S) :
    (∫⁻ x in S, f x ∂μ) ≤ eLpNorm f 2 μ * (μ S) ^ (1 / 2 : ℝ) := by
  let g : E → ℝ≥0∞ := S.indicator 1
  have hg : Measurable g := measurable_one.indicator hS
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  have hleft : (∫⁻ x, (f * g) x ∂μ) = ∫⁻ x in S, f x ∂μ := by
    rw [← lintegral_indicator hS]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ S
    · simp only [Pi.mul_apply, g, indicator_of_mem hx, Pi.one_apply, mul_one]
    · simp only [Pi.mul_apply, g, indicator_of_notMem hx, mul_zero]
  have hg₂ : (∫⁻ x, g x ^ (2 : ℝ) ∂μ) = μ S := by
    rw [← lintegral_indicator_one hS]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ S
    · simp only [g, indicator_of_mem hx, Pi.one_apply, ENNReal.one_rpow]
    · simp only [g, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hf₂ : eLpNorm f 2 μ = (∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf]
    norm_num
  rw [hleft, hg₂] at hc
  rw [hf₂]
  simpa only [one_div] using hc

/-- Domination in the second moment also bounds the first moment on a
probability space. -/
public theorem lintegral_le_secondMoment [IsProbabilityMeasure μ] {f : E → ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, f x ∂μ) ≤ eLpNorm f 2 μ := by
  simpa only [Measure.restrict_univ, measure_univ, ENNReal.one_rpow, mul_one] using
    lintegral_restrict_le_secondMoment hf MeasurableSet.univ

/-- Interpolation between a first moment and the moment of order twice p. -/
public theorem interpolate_comparison {f : E → ℝ≥0∞} (hf : AEStronglyMeasurable f μ)
    {p : ℝ} (hp : 1 < p) :
    let a := (2 * p - 1)⁻¹
    eLpNorm f (ENNReal.ofReal p) μ ≤
      (∫⁻ x, f x ∂μ) ^ a * eLpNorm f (ENNReal.ofReal (2 * p)) μ ^ (1 - a) := by
  intro a
  have ha : 0 < a := inv_pos.mpr (by linarith)
  have ha₁ : a < 1 := (inv_lt_one₀ (by linarith : 0 < 2 * p - 1)).mpr (by linarith)
  have hb : 0 < 1 - a := sub_pos.mpr ha₁
  have hp₀ : 0 < p := by linarith
  let c := p * a
  let d := p * (1 - a)
  have hc : 0 < c := mul_pos hp₀ ha
  have hd : 0 < d := mul_pos hp₀ hb
  have hpa : a * (2 * p - 1) = 1 := inv_mul_cancel₀ (by linarith)
  have he : c + d / (2 * p) = 1 := by
    have H : d / (2 * p) = (1 - a) / 2 := by dsimp [d]; field_simp [hp₀.ne']
    rw [H]
    dsimp [c]
    linarith only [hpa]
  let q := c⁻¹
  let r := 2 * p / d
  have hq : 0 < q := inv_pos.mpr hc
  have hr : 0 < r := div_pos (by linarith) hd
  have hQR : Real.HolderConjugate q r := Real.holderConjugate_iff.mpr ⟨by
    apply (one_lt_inv₀ hc).2
    linarith only [he, div_pos hd (show 0 < 2 * p by linarith)], by
    dsimp [q, r]
    rw [inv_inv, inv_div, he]⟩
  let U := fun x => f x ^ c
  let V := fun x => f x ^ d
  have hU : AEMeasurable U μ := hf.aemeasurable.pow_const c
  have hV : AEMeasurable V μ := hf.aemeasurable.pow_const d
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hQR hU hV
  have hUV (x : E) : (U * V) x = f x ^ p := by
    change f x ^ c * f x ^ d = _
    rw [← ENNReal.rpow_add_of_nonneg _ _ hc.le hd.le]
    congr 1
    dsimp [c, d]
    ring
  have hU' (x : E) : U x ^ q = f x := by
    change (f x ^ c) ^ c⁻¹ = _
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hc.ne', ENNReal.rpow_one]
  have hV' (x : E) : V x ^ r = f x ^ (2 * p) := by
    change (f x ^ d) ^ (2 * p / d) = _
    rw [← ENNReal.rpow_mul, mul_comm d, div_mul_cancel₀ _ hd.ne']
  simp_rw [hUV, hU', hV'] at hH
  have H := ENNReal.rpow_le_rpow hH (inv_nonneg.mpr hp₀.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp₀.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul] at H
  have hq' : q⁻¹ * p⁻¹ = a := by
    dsimp [q, c]
    rw [inv_inv, mul_right_comm, mul_inv_cancel₀ hp₀.ne', one_mul]
  have hr' : r⁻¹ * p⁻¹ = (2 * p)⁻¹ * (1 - a) := by
    dsimp [r, d]
    rw [inv_div]
    field_simp [hp₀.ne']
  simp only [one_div] at H
  rw [hq', hr', ENNReal.rpow_mul _ (2 * p)⁻¹ (1 - a)] at H
  have hnorm (z : ℝ) (hz : 0 < z) :
      eLpNorm f (ENNReal.ofReal z) μ = (∫⁻ x, f x ^ z ∂μ) ^ z⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hz)
      ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hz.le]
    simp only [enorm_eq_self, one_div]
  rw [hnorm p hp₀, hnorm (2 * p) (by linarith)]
  exact H

end KPZ.Comparison
