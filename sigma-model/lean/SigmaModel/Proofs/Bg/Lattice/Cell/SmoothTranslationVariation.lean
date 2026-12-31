module

public import SigmaModel.Statements.Bg.Lattice.CellPoincare
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Smooth translation variation

The segment estimate behind Paper 1, L7942–L7946.

-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg

/-- Integrating the directional derivative along a unit-parameter segment. -/
theorem Cell.integral_deriv_segment (f : Amb 2 → ℝ) (hf : ContDiff ℝ 1 f) (x h : Amb 2) :
    f (x + h) - f x = ∫ s in (0 : ℝ)..1, fderiv ℝ f (x + s • h) h := by
  have hd (s : ℝ) :
      HasDerivAt (fun s : ℝ => f (x + s • h)) (fderiv ℝ f (x + s • h) h) s := by
    have h1 := (hf.differentiable one_ne_zero (x + s • h)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => x + s • h) h s := by
      simpa using ((hasDerivAt_id s).smul_const h).const_add x
    exact h1.comp_hasDerivAt s h2
  have hc := hf.continuous_fderiv one_ne_zero
  have hcs : Continuous fun s : ℝ => fderiv ℝ f (x + s • h) h := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hcs.intervalIntegrable _ _)]
  simp

private theorem translation_eLpNorm_le (f : Amb 2 → ℝ) (hf : ContDiff ℝ 1 f)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (h : Amb 2) :
    eLpNorm (fun x => f (x + h) - f x) p volume ≤ ‖h‖ₑ * eLpNorm (fderiv ℝ f) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp'
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hpt : ∀ x, ‖f (x + h) - f x‖ₑ ^ p.toReal ≤
      ‖h‖ₑ ^ p.toReal * ∫⁻ s, ‖fderiv ℝ f (x + s • h)‖ₑ ^ p.toReal ∂μ := by
    intro x
    have hcs : Continuous fun s : ℝ => fderiv ℝ f (x + s • h) := by fun_prop
    have h1 : ‖f (x + h) - f x‖ₑ ≤ ‖h‖ₑ * eLpNorm (fun s : ℝ => fderiv ℝ f (x + s • h)) p μ := by
      rw [Cell.integral_deriv_segment f hf, intervalIntegral.integral_of_le zero_le_one]
      calc _ ≤ ∫⁻ s, ‖fderiv ℝ f (x + s • h) h‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ s, ‖h‖ₑ * ‖fderiv ℝ f (x + s • h)‖ₑ ∂μ := by
            refine lintegral_mono fun s => ?_
            rw [mul_comm]
            exact ContinuousLinearMap.le_opENorm _ _
        _ = ‖h‖ₑ * eLpNorm (fun s : ℝ => fderiv ℝ f (x + s • h)) 1 μ := by
            rw [lintegral_const_mul _ hcs.enorm.measurable,
              eLpNorm_one_eq_lintegral_enorm hcs.aestronglyMeasurable]
        _ ≤ _ := by
            gcongr
            exact eLpNorm_le_eLpNorm_of_exponent_le hp
    calc _ ≤ (‖h‖ₑ * eLpNorm (fun s : ℝ => fderiv ℝ f (x + s • h)) p μ) ^ p.toReal := by gcongr
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hpr.le,
          eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' hcs.aestronglyMeasurable,
          ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hpr.ne', ENNReal.rpow_one]
  have hsum : ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ p.toReal ≤
      ‖h‖ₑ ^ p.toReal * ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ p.toReal := by
    calc _ ≤ ∫⁻ x, ‖h‖ₑ ^ p.toReal * ∫⁻ s, ‖fderiv ℝ f (x + s • h)‖ₑ ^ p.toReal ∂μ :=
          lintegral_mono hpt
      _ = ‖h‖ₑ ^ p.toReal * ∫⁻ x, ∫⁻ s, ‖fderiv ℝ f (x + s • h)‖ₑ ^ p.toReal ∂μ := by
          rw [lintegral_const_mul']
          exact ENNReal.rpow_ne_top_of_nonneg hpr.le enorm_ne_top
      _ = ‖h‖ₑ ^ p.toReal * ∫⁻ s, ∫⁻ x, ‖fderiv ℝ f (x + s • h)‖ₑ ^ p.toReal ∂volume ∂μ := by
          rw [lintegral_lintegral_swap]
          exact Continuous.aemeasurable (by fun_prop)
      _ = _ := by
          congr 1
          have : ∀ s : ℝ, ∫⁻ x, ‖fderiv ℝ f (x + s • h)‖ₑ ^ p.toReal =
              ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ p.toReal :=
            fun s => lintegral_add_right_eq_self (fun x => ‖fderiv ℝ f x‖ₑ ^ p.toReal) (s • h)
          simp [this]
  have hdc : Continuous fun x => f (x + h) - f x := by
    have := hf.continuous
    fun_prop
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' hdc.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' hc.aestronglyMeasurable]
  calc _ ≤ (‖h‖ₑ ^ p.toReal * ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by gcongr
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div,
        div_self hpr.ne', ENNReal.rpow_one]

theorem SmoothTranslationVariation.proof : SmoothTranslationVariation.Stmt := by
  intro f hf
  have hdiff : ∀ h, Continuous fun x => f (x + h) - f x := fun h => by
    have := hf.continuous
    fun_prop
  refine ⟨fun hi h => ?_, fun hi h => ?_⟩
  · have hk := translation_eLpNorm_le f hf 1 le_rfl ENNReal.one_ne_top h
    have e1 : (∫ x, |f (x + h) - f x|) = (eLpNorm (fun x => f (x + h) - f x) 1 volume).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm (hdiff h).aestronglyMeasurable,
        ← integral_norm_eq_lintegral_enorm (hdiff h).aestronglyMeasurable]
      rfl
    have e2 : (∫ x, ‖fderiv ℝ f x‖) = (eLpNorm (fderiv ℝ f) 1 volume).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable]
    rw [e1, e2, mul_comm, ← toReal_enorm h, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top enorm_ne_top (memLp_one_iff_integrable.2 hi).eLpNorm_ne_top) hk
  · have hk := translation_eLpNorm_le f hf 2 (by norm_num) (by norm_num) h
    have hfin : ‖h‖ₑ * eLpNorm (fderiv ℝ f) 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top enorm_ne_top hi.eLpNorm_ne_top
    have hm : MemLp (fun x => f (x + h) - f x) 2 volume :=
      hk.trans_lt hfin.lt_top
    have sq : ∀ {E : Type} [NormedAddCommGroup E] (g : Amb 2 → E), MemLp g 2 volume →
        (∫ x, ‖g x‖ ^ 2) = (eLpNorm g 2 volume).toReal ^ 2 := by
      intro E _ g hg
      rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
        ENNReal.toReal_ofReal (by positivity)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    calc (∫ x, |f (x + h) - f x| ^ 2) = _ := sq _ hm
      _ ≤ (‖h‖ₑ * eLpNorm (fderiv ℝ f) 2 volume).toReal ^ 2 := by
          gcongr
      _ = _ := by rw [ENNReal.toReal_mul, toReal_enorm, mul_pow, sq _ hi]

end SigmaModel.Bg

