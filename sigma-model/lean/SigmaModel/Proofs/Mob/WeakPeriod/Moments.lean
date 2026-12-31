module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Moment conversion for MobCostWeakPeriod
L5392–L5399. Moment estimates give integrated bounds on the energy errors.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobWeakPeriod

theorem integral_norm_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (f : Ω → E) {p C : ℝ}
    (hp : 1 ≤ p) (hC : 0 ≤ C) (hf : AEStronglyMeasurable f μ)
    (h : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C) :
    Integrable (fun q => ‖f q‖) μ ∧ (∫ q, ‖f q‖ ∂μ) ≤ C := by
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hm : MemLp f (ENNReal.ofReal p) μ := h.trans_lt ENNReal.ofReal_lt_top
  have hi := (hm.integrable hp').norm
  refine ⟨hi, ?_⟩
  have h1 := (eLpNorm_le_eLpNorm_of_exponent_le (f := f) hp').trans h
  rw [eLpNorm_one_eq_lintegral_enorm hf,
    ← ofReal_integral_norm_eq_lintegral_enorm (hm.integrable hp')] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp h1

theorem integral_one_add_norm_sq_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (f : Ω → E) {p C : ℝ}
    (hp : 2 ≤ p) (hC : 0 ≤ C) (hf : AEStronglyMeasurable f μ)
    (h : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C) :
    Integrable (fun q => (1 + ‖f q‖) ^ 2) μ ∧
      (∫ q, (1 + ‖f q‖) ^ 2 ∂μ) ≤ 2 * (1 + C ^ 2) := by
  have hp' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp
  have h₂ := (eLpNorm_le_eLpNorm_of_exponent_le (f := f) hp').trans h
  have h₂m : MemLp f 2 μ := h₂.trans_lt ENNReal.ofReal_lt_top
  have hs := (memLp_two_iff_integrable_sq_norm hf).mp h₂m
  have hsn : (∫ q, ‖f q‖ ^ 2 ∂μ) ≤ C ^ 2 := by
    have he := eLpNorm_norm_rpow (p := 1) f hf (by norm_num : (0 : ℝ) < 2)
    rw [one_mul, ENNReal.ofReal_ofNat, ENNReal.rpow_two] at he
    simp only [Real.rpow_two] at he
    rw [eLpNorm_one_eq_lintegral_enorm hs.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hs] at he
    have he' : (fun q => ‖‖f q‖ ^ 2‖) = fun q => ‖f q‖ ^ 2 := by
      funext q
      rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [he'] at he
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).mp
    rw [he, ENNReal.ofReal_pow hC]
    exact pow_le_pow_left' h₂ 2
  have h₁ := h₂m.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hi : Integrable (fun q => (1 + ‖f q‖) ^ 2) μ := by
    have hh := ((integrable_const (1 : ℝ)).add (h₁.norm.const_mul 2)).add hs
    apply hh.congr
    exact Filter.Eventually.of_forall fun q => by
      change 1 + 2 * ‖f q‖ + ‖f q‖ ^ 2 = (1 + ‖f q‖) ^ 2
      ring
  refine ⟨hi, ?_⟩
  have hh : Integrable (fun q => 2 * (1 + ‖f q‖ ^ 2)) μ :=
    ((integrable_const _).add hs).const_mul _
  calc
    _ ≤ ∫ q, 2 * (1 + ‖f q‖ ^ 2) ∂μ := integral_mono hi hh fun q => by
      nlinarith [sq_nonneg (‖f q‖ - 1)]
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (integrable_const _) hs]
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul]
      linarith

end SigmaModel.MobWeakPeriod
