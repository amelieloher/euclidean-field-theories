module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Recovering the second moment from probability measures with a density

Used for the boundary cost at L5586–L5592, by localization and conditional trace bounds.
-/

public section

namespace SigmaModel.MobBoundary

open MeasureTheory
open scoped ENNReal

theorem lpNorm_two_eq_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf, Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two, Real.norm_eq_abs, sq_abs]

theorem integral_mul_le_lpNorm_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hf₀ : ∀ x, 0 ≤ f x)
    (hg₀ : ∀ x, 0 ≤ g x) :
    (∫ x, f x * g x ∂μ) ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (p := 2) (q := 2) Real.HolderConjugate.two_two
    (.of_forall hf₀) (.of_forall hg₀) (by simpa using hf) (by simpa using hg)
  rw [lpNorm_two_eq_sqrt hf.aestronglyMeasurable, lpNorm_two_eq_sqrt hg.aestronglyMeasurable,
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simpa [Real.rpow_two] using h

theorem eLpNorm_le_of_weighted_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (hf₂ : MemLp f 2 μ)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w : Ω → ℝ, Measurable w → (∀ x, 0 ≤ w x) → MemLp w 2 μ →
      (∫ x, w x ∂μ) = 1 →
      let ν := μ.withDensity fun x => ENNReal.ofReal (w x)
      (∫ x, f x ∂ν) ≤ C * lpNorm w 2 μ) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal C := by
  have hfi := hf₂.integrable (by norm_num)
  by_cases hz : (∫ x, f x ∂μ) = 0
  · have hzero := (integral_eq_zero_iff_of_nonneg hf₀ hfi).mp hz
    rw [eLpNorm_congr_ae hzero, eLpNorm_zero]
    exact zero_le
  let m := ∫ x, f x ∂μ
  have hm : 0 < m := lt_of_le_of_ne (integral_nonneg hf₀) (Ne.symm hz)
  let w : Ω → ℝ := fun x => m⁻¹ * f x
  have hw : Measurable w := measurable_const.mul hf
  have hw₀ (x : Ω) : 0 ≤ w x := mul_nonneg (inv_nonneg.mpr hm.le) (hf₀ x)
  have hw₂ : MemLp w 2 μ := hf₂.const_mul _
  have hw₁ : (∫ x, w x ∂μ) = 1 := by
    simp [w, integral_const_mul, ← show m = ∫ x, f x ∂μ from rfl, hm.ne']
  have hb := h w hw hw₀ hw₂ hw₁
  dsimp only at hb
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hb
  simp only [ENNReal.toReal_ofReal (hw₀ _), smul_eq_mul] at hb
  have he : (∫ x, w x * f x ∂μ) = m⁻¹ * (∫ x, f x ^ 2 ∂μ) := by
    simp only [w, pow_two, mul_assoc, integral_const_mul]
  rw [he] at hb
  have hw_norm : lpNorm w 2 μ = m⁻¹ * lpNorm f 2 μ := by
    change lpNorm (m⁻¹ • f) 2 μ = _
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
  rw [hw_norm, lpNorm_two_eq_sqrt hf₂.aestronglyMeasurable] at hb
  have hsq : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hb' : (∫ x, f x ^ 2 ∂μ) ≤ C * Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
    apply le_of_mul_le_mul_left ?_ (inv_pos.mpr hm)
    simpa only [mul_left_comm] using hb
  have hs := Real.sq_sqrt hsq
  have hle : Real.sqrt (∫ x, f x ^ 2 ∂μ) ≤ C := by
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (lt_of_le_of_lt hC hn)]
  rw [← ofReal_lpNorm hf₂, lpNorm_two_eq_sqrt hf₂.aestronglyMeasurable]
  exact ENNReal.ofReal_le_ofReal hle

end SigmaModel.MobBoundary

