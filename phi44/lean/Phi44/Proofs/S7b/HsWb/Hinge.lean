module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Comparison of Lᵖ norms from the integrals of positive parts. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Phi44.Proofs

private theorem hsWb_hinge_int {a q : ℝ} (ha : 0 ≤ a) (hq : 1 < q) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 2)) * ENNReal.ofReal (max (a - t) 0)) =
      ENNReal.ofReal (a ^ q / (q * (q - 1))) := by
  let f (t : ℝ) := t ^ (q - 2) * (a - t)
  have he : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 2)) * ENNReal.ofReal (max (a - t) 0)) =
      ∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal (f t) := by
    have hm : Ioc (0 : ℝ) a ∩ Ioi 0 = Ioc 0 a := inter_eq_left.mpr fun _ ht => ht.1
    rw [← hm, ← Measure.restrict_restrict measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    by_cases hta : t ≤ a
    · have hmem : t ∈ Ioc (0 : ℝ) a := ⟨ht, hta⟩
      rw [indicator_of_mem hmem, max_eq_left (sub_nonneg.mpr hta), ENNReal.ofReal_mul]
      exact Real.rpow_nonneg ht.le _
    · have hn : t ∉ Ioc (0 : ℝ) a := fun h => hta h.2
      rw [indicator_of_notMem hn, max_eq_right (sub_nonpos.mpr (le_of_not_ge hta)),
        ENNReal.ofReal_zero, mul_zero]
  have h₁ : IntervalIntegrable (fun t : ℝ => t ^ (q - 2)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h₂ : IntervalIntegrable (fun t : ℝ => t ^ (q - 1)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi : (∫ t in Ioc (0 : ℝ) a, f t) = a ^ q / (q * (q - 1)) := by
    rw [← intervalIntegral.integral_of_le ha]
    have hsplit : (∫ t in (0 : ℝ)..a, f t) =
        ∫ t in (0 : ℝ)..a, a * t ^ (q - 2) - t ^ (q - 1) := by
      rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      dsimp [f]
      have hp : t ^ (q - 2) * t = t ^ (q - 1) := by
        nth_rw 2 [← Real.rpow_one t]
        rw [← Real.rpow_add ht.1]
        congr 1; ring
      rw [mul_sub, hp, mul_comm _ a]
    rw [hsplit, intervalIntegral.integral_sub (h₁.const_mul a) h₂,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      integral_rpow (Or.inl (by linarith))]
    rw [show q - 2 + 1 = q - 1 by ring, show q - 1 + 1 = q by ring,
      Real.zero_rpow (by linarith : q - 1 ≠ 0), Real.zero_rpow (by linarith : q ≠ 0)]
    simp only [sub_zero]
    have hpow : a * a ^ (q - 1) = a ^ q := by
      rcases ha.eq_or_lt with rfl | ha
      · simp [Real.zero_rpow (by linarith : q ≠ 0)]
      · nth_rw 1 [← Real.rpow_one a]
        rw [← Real.rpow_add ha]
        congr 1
        ring
    rw [← mul_div_assoc, hpow]
    field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]
    ring
  have hf : Integrable f (volume.restrict (Ioc (0 : ℝ) a)) := by
    refine ((h₁.const_mul a).sub h₂).1.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    dsimp [f]
    rw [mul_sub, mul_comm (t ^ (q - 2)) a]
    congr 1
    calc
      _ = t ^ (q - 2) * t ^ (1 : ℝ) := by rw [← Real.rpow_add ht.1]; congr 1; ring
      _ = _ := by rw [Real.rpow_one]
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hf, hi]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (sub_nonneg.mpr ht.2)

private theorem hsWb_hinge_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {r : Ω → ℝ} (hr : Integrable r μ) (hrm : Measurable r)
    (hr₀ : ∀ y, 0 ≤ r y) {q : ℝ} (hq : 1 < q) :
    ENNReal.ofReal (q * (q - 1)) *
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 2)) *
        ENNReal.ofReal (∫ y, max (r y - t) 0 ∂μ)) =
      ∫⁻ y, ENNReal.ofReal (r y) ^ q ∂μ := by
  have hfold (t : ℝ) : ENNReal.ofReal (∫ y, max (r y - t) 0 ∂μ) =
      ∫⁻ y, ENNReal.ofReal (max (r y - t) 0) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal ((hr.sub (integrable_const t)).sup (integrable_const 0))
      (ae_of_all _ fun _ => le_max_right _ _)
  have hinner (t : ℝ) :
      ENNReal.ofReal (t ^ (q - 2)) * ENNReal.ofReal (∫ y, max (r y - t) 0 ∂μ) =
      ∫⁻ y, ENNReal.ofReal (t ^ (q - 2)) * ENNReal.ofReal (max (r y - t) 0) ∂μ := by
    rw [hfold, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [hinner]
  rw [lintegral_lintegral_swap (f := fun t y =>
    ENNReal.ofReal (t ^ (q - 2)) * ENNReal.ofReal (max (r y - t) 0)) (by
      apply Measurable.aemeasurable
      exact (measurable_fst.pow_const _).ennreal_ofReal.mul
        (((hrm.comp measurable_snd).sub measurable_fst).max measurable_const).ennreal_ofReal),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr fun y => ?_
  rw [hsWb_hinge_int (hr₀ y) hq, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (hr₀ y) (by linarith : 0 ≤ q)]
  congr 1
  field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]

private theorem hsWb_hinge_compare_measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {r s : Ω → ℝ} (hr : Integrable r μ) (hs : Integrable s μ)
    (hrm : Measurable r) (hsm : Measurable s) (hr₀ : ∀ y, 0 ≤ r y) (hs₀ : ∀ y, 0 ≤ s y)
    (h : ∀ t ≥ 0, (∫ y, max (r y - t) 0 ∂μ) ≤ ∫ y, max (s y - t) 0 ∂μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : eLpNorm r p μ ≤ eLpNorm s p μ := by
  rcases eq_or_lt_of_le hp with rfl | hp₁
  · have h₀ := h 0 le_rfl
    simp only [sub_zero] at h₀
    rw [show (fun y => max (r y) 0) = r from funext fun y => max_eq_left (hr₀ y),
      show (fun y => max (s y) 0) = s from funext fun y => max_eq_left (hs₀ y)] at h₀
    rw [eLpNorm_one_eq_lintegral_enorm hr.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_enorm hs.aestronglyMeasurable]
    have he (f : Ω → ℝ) (hf : ∀ y, 0 ≤ f y) :
        (fun y => ‖f y‖ₑ) = fun y => ENNReal.ofReal (f y) := by
      funext y
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hf y)]
    rw [he r hr₀, he s hs₀,
      ← ofReal_integral_eq_lintegral_ofReal hr (ae_of_all _ hr₀),
      ← ofReal_integral_eq_lintegral_ofReal hs (ae_of_all _ hs₀)]
    exact ENNReal.ofReal_le_ofReal h₀
  by_cases hpTop : p = ∞
  · subst p
    rw [eLpNorm_exponent_top hr.aestronglyMeasurable, eLpNorm_exponent_top hs.aestronglyMeasurable]
    by_cases htop : eLpNormEssSup s μ = ∞
    · rw [htop]
      exact le_top
    let C := (eLpNormEssSup s μ).toReal
    have hC : ENNReal.ofReal C = eLpNormEssSup s μ := ENNReal.ofReal_toReal htop
    have hbound : ∀ᵐ y ∂μ, s y ≤ C := by
      filter_upwards [ae_le_eLpNormEssSup (f := s) (μ := μ)] with y hy
      rw [← hC, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hs₀ y)] at hy
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hy
    have hzero : (∫ y, max (r y - C) 0 ∂μ) = 0 := by
      apply le_antisymm _ (integral_nonneg fun _ => le_max_right _ _)
      refine (h C ENNReal.toReal_nonneg).trans_eq ?_
      refine (integral_congr_ae (hbound.mono fun y hy => ?_)).trans (integral_zero Ω ℝ)
      exact max_eq_right (sub_nonpos.mpr hy)
    have hz := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
      ((hr.sub (integrable_const C)).sup (integrable_const 0))).mp hzero
    rw [← hC]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [hz] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hr₀ y)]
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq hy)
  have hq : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpTop).mpr hp₁
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans hp₁).ne' hpTop hr.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans hp₁).ne' hpTop hs.aestronglyMeasurable]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  simp only [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hr₀ _), abs_of_nonneg (hs₀ _)]
  rw [← hsWb_hinge_moment hr hrm hr₀ hq, ← hsWb_hinge_moment hs hsm hs₀ hq]
  refine mul_le_mul_right ?_ _
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (h t ht.le)) _

/-- Domination of integrals of positive parts gives domination of Lᵖ norms,
including the essential supremum. -/
public theorem hsWb_eLpNorm_of_hinge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {r s : Ω → ℝ} (hr : Integrable r μ) (hs : Integrable s μ)
    (hr₀ : ∀ y, 0 ≤ r y) (hs₀ : ∀ y, 0 ≤ s y)
    (h : ∀ t ≥ 0, (∫ y, max (r y - t) 0 ∂μ) ≤ ∫ y, max (s y - t) 0 ∂μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : eLpNorm r p μ ≤ eLpNorm s p μ := by
  let R y := max (hr.aestronglyMeasurable.mk r y) 0
  let S y := max (hs.aestronglyMeasurable.mk s y) 0
  have hR : r =ᵐ[μ] R := hr.aestronglyMeasurable.ae_eq_mk.mono fun y hy => by
    simp only [R, ← hy, max_eq_left (hr₀ y)]
  have hS : s =ᵐ[μ] S := hs.aestronglyMeasurable.ae_eq_mk.mono fun y hy => by
    simp only [S, ← hy, max_eq_left (hs₀ y)]
  rw [eLpNorm_congr_ae hR, eLpNorm_congr_ae hS]
  refine hsWb_hinge_compare_measurable (hr.congr hR) (hs.congr hS)
    (hr.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const)
    (hs.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) (fun t ht => ?_) hp
  have heR : (fun y => max (r y - t) 0) =ᵐ[μ] fun y => max (R y - t) 0 :=
    hR.mono fun _ hy => congrArg (fun a => max (a - t) 0) hy
  have heS : (fun y => max (s y - t) 0) =ᵐ[μ] fun y => max (S y - t) 0 :=
    hS.mono fun _ hy => congrArg (fun a => max (a - t) 0) hy
  rw [← integral_congr_ae heR, ← integral_congr_ae heS]
  exact h t ht

end Phi44.Proofs
