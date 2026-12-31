module

public import SigmaModel.Defs.Loc.Determinant
public import SigmaModel.Proofs.Loc.LogDet.Strip
public import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The normalized Laplacian bulk logarithm is the integral of the transverse rate (L3142-L3145). -/

public section

open Real Set MeasureTheory
open scoped Interval

namespace SigmaModel.LocLogDetStrip

private theorem periodLog_longitudinal (y : ℝ) :
    Function.Periodic (fun x => log (symbol x y)) (2 * π) := by
  intro x
  simp [symbol, cos_add_two_pi]

private theorem periodLog_transverse (x : ℝ) :
    Function.Periodic (fun y => log (symbol x y)) (2 * π) := by
  intro y
  simp [symbol, cos_add_two_pi]

private theorem longitudinalAverage {s : ℝ} (h₀ : 0 < s) (h₁ : s < 1) :
    (∫ x in (0 : ℝ)..2 * π, log (symbol x (2 * π * s))) = (2 * π) * rate s := by
  let q : ℂ := (exp (-rate s) : ℝ)
  have hq : ‖q‖ < 1 := by
    change ‖(exp (-rate s) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_lt_one_iff.mpr (neg_neg_of_pos (rate_pos h₀ h₁))
  have hnonzero (x : ℝ) : Complex.exp ((x : ℂ) * Complex.I) - q ≠ 0 := by
    intro h
    have hm : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := by simp [Complex.norm_exp]
    rw [sub_eq_zero.mp h] at hm
    linarith
  let f (x : ℝ) := log ‖Complex.exp ((x : ℂ) * Complex.I) - q‖
  have hf : Continuous f := by
    apply Continuous.log (by fun_prop)
    exact fun x => norm_ne_zero_iff.mpr (hnonzero x)
  have hav := circleAverage_log_norm_sub_const₀ hq
  rw [circleAverage_def] at hav
  simp only [circleMap_zero, Complex.ofReal_one, one_mul, smul_eq_mul] at hav
  have hi : (∫ x in (0 : ℝ)..2 * π, f x) = 0 :=
    (mul_eq_zero.mp hav).resolve_left (inv_ne_zero (by positivity))
  have hpoint (x : ℝ) : log (symbol x (2 * π * s)) = rate s + 2 * f x := by
    rw [symbol_factor, log_mul (exp_ne_zero _) (pow_ne_zero _ (norm_ne_zero_iff.mpr
      (hnonzero x))), log_exp, log_pow]
    rfl
  simp_rw [hpoint]
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hf.intervalIntegrable 0 (2 * π)).const_mul 2),
    intervalIntegral.integral_const_mul, hi, intervalIntegral.integral_const]
  simp [mul_comm]

private theorem symbol_half_angles (x y : ℝ) :
    symbol x y = 4 * sin (x / 2) ^ 2 + 4 * sin (y / 2) ^ 2 := by
  have h (v : ℝ) : cos v = 1 - 2 * sin (v / 2) ^ 2 := by
    nth_rw 1 [show v = 2 * (v / 2) by ring]
    rw [cos_two_mul]
    linarith [sin_sq_add_cos_sq (v / 2)]
  unfold symbol
  rw [h x, h y]
  ring

private theorem normLogSymbol_le {x y : ℝ} (hy : sin (y / 2) ≠ 0) :
    ‖log (symbol x y)‖ ≤ log 8 + 2 * ‖log (sin (y / 2))‖ := by
  have hl : 0 < sin (y / 2) ^ 2 := sq_pos_of_ne_zero hy
  have hsym : sin (y / 2) ^ 2 ≤ symbol x y := by
    rw [symbol_half_angles]
    nlinarith only [sq_nonneg (sin (x / 2)), hl]
  have hu : symbol x y ≤ 8 := by unfold symbol; linarith [neg_one_le_cos x, neg_one_le_cos y]
  have hmin := log_le_log hl hsym
  have hmax := log_le_log (hl.trans_le hsym) hu
  rw [log_pow] at hmin
  simp only [Real.norm_eq_abs]
  have hlog : 0 ≤ log (8 : ℝ) := log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith [le_abs_self (log (sin (y / 2))),
    neg_abs_le (log (sin (y / 2))), abs_nonneg (log (sin (y / 2)))]

private theorem sin_half_ne_zero {y : ℝ} (hy : y ∈ Icc (-π) π) (hy₀ : y ≠ 0) :
    sin (y / 2) ≠ 0 := by
  rcases lt_or_gt_of_ne hy₀ with hn | hp
  · have hs := sin_pos_of_pos_of_lt_pi (show 0 < -(y / 2) by linarith)
      (show -(y / 2) < π by linarith [hy.1, pi_pos])
    rw [sin_neg] at hs
    exact (show sin (y / 2) < 0 by linarith).ne
  · exact (sin_pos_of_pos_of_lt_pi (by linarith)
      (show y / 2 < π by linarith [hy.2, pi_pos])).ne'

private theorem logSymbol_integrable :
    IntegrableOn (fun p : ℝ × ℝ => log (symbol p.2 p.1))
      (Icc (-π) π ×ˢ Icc (-π) π) ((volume : Measure ℝ).prod volume) := by
  let I := Icc (-π) π
  let μ : Measure ℝ := volume.restrict I
  have hπ : -π ≤ π := by linarith [pi_pos]
  have hi : Integrable (fun y => log (sin (y / 2))) μ := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hπ).1
    have hsin := intervalIntegrable_log_sin (a := -π / 2) (b := π / 2)
    have hscaled := hsin.comp_mul_right (c := (2 : ℝ)⁻¹) (by norm_num)
    have hends (x : ℝ) : x / 2 / (2 : ℝ)⁻¹ = x := by field_simp
    simpa only [hends, ← div_eq_mul_inv, Function.comp_apply] using hscaled
  have hg := ((integrable_const (μ := μ) (log 8)).add (hi.norm.const_mul 2)).comp_fst μ
  change Integrable _ (((volume : Measure ℝ).prod volume).restrict (I ×ˢ I))
  rw [← Measure.prod_restrict]
  apply hg.mono' (Measurable.aestronglyMeasurable (by unfold symbol; fun_prop))
  have hy : ∀ᵐ y ∂μ, y ∈ I := ae_restrict_mem measurableSet_Icc
  have hne : ∀ᵐ y ∂μ, y ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hy,
    Measure.quasiMeasurePreserving_fst.ae hne]
    with p hp hp0
  exact normLogSymbol_le (sin_half_ne_zero hp hp0)

private theorem integralLogSymbol_rectangle :
    (∫ p in Icc (fun _ : Fin 2 => -π) (fun _ => π), log (formSymbol laplaceForm p)) =
      ∫ y in Icc (-π) π, ∫ x in Icc (-π) π, log (symbol x y) := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have he : MeasurePreserving e volume volume := volume_preserving_piFinTwo _
  have hs : e ⁻¹' (Icc (-π) π ×ˢ Icc (-π) π) = Icc (fun _ => -π) (fun _ => π) := by
    ext p
    simp only [e, MeasurableEquiv.piFinTwo_apply, mem_preimage, mem_prod, mem_Icc, Pi.le_def,
      Fin.forall_fin_two]
    tauto
  have hsym (x y : ℝ) : symbol x y = symbol y x := by unfold symbol; ring
  simp_rw [symbol_eq]
  conv_lhs => arg 2; ext p; rw [hsym]
  rw [← hs]
  change (∫ p in e ⁻¹' _, (fun z : ℝ × ℝ => log (symbol z.2 z.1)) (e p)) = _
  calc
    _ = ∫ p in Icc (-π) π ×ˢ Icc (-π) π, log (symbol p.2 p.1) :=
      he.setIntegral_preimage_emb e.measurableEmbedding _ _
    _ = _ := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod _ logSymbol_integrable

private theorem integrate_transverse :
    (∫ y in Icc (-π) π, ∫ x in Icc (-π) π, log (symbol x y)) =
      (2 * π) ^ 2 * ∫ s in (0 : ℝ)..1, rate s := by
  have hπ : -π ≤ π := by linarith [pi_pos]
  have h₂π : 0 < 2 * π := by positivity
  have hshift (f : ℝ → ℝ) (hf : Function.Periodic f (2 * π)) :
      (∫ x in (-π)..π, f x) = ∫ x in (0 : ℝ)..2 * π, f x := by
    simpa only [show -π + 2 * π = π by ring, zero_add] using hf.intervalIntegral_add_eq (-π) 0
  simp_rw [setIntegral_congr_set (Ioc_ae_eq_Icc.symm), ← intervalIntegral.integral_of_le hπ]
  have hperiod : Function.Periodic (fun y => ∫ x in (-π)..π, log (symbol x y)) (2 * π) := by
    intro y
    simp_rw [periodLog_transverse _ y]
  rw [hshift _ hperiod]
  simp_rw [hshift _ (periodLog_longitudinal _)]
  have hlong : (∫ y in (0 : ℝ)..2 * π, ∫ x in (0 : ℝ)..2 * π, log (symbol x y)) =
      ∫ y in (0 : ℝ)..2 * π, (2 * π) * rate (y / (2 * π)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le h₂π.le
    intro y hy
    have hy₀ : 0 < y / (2 * π) := div_pos hy.1 h₂π
    have hy₁ : y / (2 * π) < 1 := (div_lt_one h₂π).2 hy.2
    have he : 2 * π * (y / (2 * π)) = y := by field_simp
    simpa only [he] using longitudinalAverage hy₀ hy₁
  rw [hlong, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div rate h₂π.ne']
  rw [zero_div, div_self h₂π.ne', smul_eq_mul]
  ring

theorem averageLog_eq : locAverageLog laplaceForm = ∫ s in (0 : ℝ)..1, rate s := by
  rw [locAverageLog, integralLogSymbol_rectangle, integrate_transverse]
  have h : 0 < 2 * π := by positivity
  field_simp

end SigmaModel.LocLogDetStrip