module

public import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Sec06.Analysis.Normalize
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Common.Moments

/-!
# Replacing a tilted heat kernel by the free heat kernel

The deterministic estimate uses the mass-one normalization inequality in
the proof of Lemma 6.9, on the planar lift. The error is a heat average
of the pointwise deviation of the exponential weight.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.FirstOrder

open Foundations.HeightHeat

/-- The probability measure of a free endpoint at one centre. -/
@[expose] public noncomputable def freeEndpoint (s : ℝ) (x : Plane) : Measure Plane :=
  volume.withDensity fun z => ENNReal.ofReal (heatKernel s (x - z))

public theorem freeEndpoint_integral {s : ℝ} (hs : 0 < s) (x : Plane) (f : Plane → ℝ) :
    (∫ z, f z ∂freeEndpoint s x) = ∫ z, heatKernel s (x - z) * f z := by
  rw [freeEndpoint, integral_withDensity_eq_integral_toReal_smul]
  · simp only [ENNReal.toReal_ofReal (kernel_pos hs _).le, smul_eq_mul]
  · unfold heatKernel
    fun_prop
  · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top

public theorem freeEndpoint_probability {s : ℝ} (hs : 0 < s) (x : Plane) :
    IsProbabilityMeasure (freeEndpoint s x) := by
  have hmass : freeEndpoint s x Set.univ = ENNReal.ofReal 1 := by
    rw [freeEndpoint, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (kernel_integrable hs x)
        (ae_of_all _ fun _ => (kernel_pos hs _).le), kernel_mass hs]
  exact ⟨by simpa only [ENNReal.ofReal_one] using hmass⟩

private theorem abs_exp_sub_one_le (u b : ℝ) (hb : |u| ≤ b) :
    |Real.exp u - 1| ≤ Real.exp b * |u| := by
  have hb0 := (abs_nonneg u).trans hb
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hu))]
    have he := Real.add_one_le_exp (-u)
    rw [Real.exp_neg, inv_eq_one_div] at he
    have he' := (le_div_iff₀ (Real.exp_pos u)).mp he
    have hu' := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by simpa only [abs_of_nonneg hu] using hb)) hu
    nlinarith only [he', hu']
  · have hu' := le_of_not_ge hu
    rw [abs_of_nonpos hu', abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu'))]
    have h := mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr hb0) (neg_nonneg.mpr hu')
    linarith only [h, Real.add_one_le_exp u]

public theorem density_error_le {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hh : IsPeriodic l h) (hm : cellMean l h = 0)
    {s : ℝ} (hs : 0 < s) (x : Plane) {f : Plane → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B) :
    |(∫ z, f z ∂maximiser s h x) - ∫ z, f z ∂freeEndpoint s x| ≤
      2 * B * ∫ z, Real.exp (osc h) * |h z| ∂freeEndpoint s x := by
  let μ := freeEndpoint s x
  let : IsProbabilityMeasure μ := freeEndpoint_probability hs x
  let q := fun z => Real.exp (h z)
  let Z := ∫ z, q z ∂μ
  have hab (z : Plane) : |h z| ≤ osc h := by
    have hc := Foundations.Tools.abs_center_le_osc hl hlt hh z
    change |h z - cellMean l h| ≤ osc h at hc
    rwa [hm, sub_zero] at hc
  have hq : Integrable q μ := Integrable.of_bound h.continuous.measurable.exp.aestronglyMeasurable
    (Real.exp (osc h)) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hab z)))
  have hZ : 0 < Z := by
    rw [show Z = ∫ z, q z ∂μ from rfl, freeEndpoint_integral hs]
    exact average_pos hs h.continuous.measurable (fun z => (le_abs_self _).trans (hab z)) x
  have hvar := normalizeDensity_partVariation Plane μ q hq
    (ae_of_all _ fun z => (Real.exp_pos (h z)).le) hZ
  have hmass : heatAverage s (fun z => Real.exp (h z)) x = Z := by
    simp only [Z, μ, q, freeEndpoint_integral hs, heatAverage]
  have heq : (∫ z, f z ∂maximiser s h x) = ∫ z, f z * (q z / Z) ∂μ := by
    rw [maximiser_integral_eq hs h.continuous.measurable x
      (show 0 < heatAverage s (fun z => Real.exp (h z)) x by
        simpa only [Z, μ, q, freeEndpoint_integral hs, heatAverage] using hZ),
      freeEndpoint_integral hs, hmass, heatAverage, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun z => by dsimp only [q]; ring)
  have hfi : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable B
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hb z)
  have hprod : Integrable (fun z => f z * (q z / Z)) μ := by
    refine ((hq.div_const Z).const_mul B).mono' (hf.mul (h.continuous.measurable.exp.div_const Z)).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hZ.le)]
      exact mul_le_mul_of_nonneg_right (hb z) (div_nonneg (Real.exp_pos _).le hZ.le)
  have hosc : Integrable (fun z => Real.exp (osc h) * |h z|) μ :=
    (Integrable.of_bound (continuous_abs.comp h.continuous).measurable.aestronglyMeasurable (osc h)
      (ae_of_all _ fun z => by
        change ‖|h z|‖ ≤ osc h
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact hab z)).const_mul _
  calc
    _ = |∫ z, f z * (q z / Z - 1) ∂μ| := by
      rw [heq, ← integral_sub hprod hfi]
      simp only [mul_sub, mul_one]
    _ ≤ ∫ z, B * |q z / Z - 1| ∂μ := by
      have hi := ((hq.div_const Z).sub (integrable_const 1)).abs.const_mul B
      have hn := (hprod.sub hfi).norm
      calc
        _ ≤ ∫ z, ‖f z * (q z / Z - 1)‖ ∂μ := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (μ := μ) (fun z => f z * (q z / Z - 1)))
        _ ≤ _ := integral_mono (by simpa only [mul_sub, mul_one, Pi.sub_apply] using hn) hi fun z => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul]
      have hdev := integral_mono ((hq.sub (integrable_const 1)).abs) hosc
        (fun z => abs_exp_sub_one_le (h z) (osc h) (hab z))
      calc
        _ ≤ B * (2 * ∫ z, |q z - 1| ∂μ) := mul_le_mul_of_nonneg_left hvar hB
        _ ≤ _ := by rw [mul_left_comm B, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hdev (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB)

public theorem pairing_bound (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (m n : Measure Plane) [IsProbabilityMeasure m] [IsProbabilityMeasure n] :
    0 ≤ pairing η d v l m n ∧ pairing η d v l m n ≤ v * rescale d η.autocorr 0 := by
  have hw z := moments_periodized_pairPotential_bounds η hd hv
    ((ENNReal.ofReal_pos.mpr hd).trans_le hdl) hdl z
  have h0 : 0 ≤ pairing η d v l m n := integral_nonneg (μ := m) (fun a =>
    integral_nonneg (μ := n) (fun b => (hw (a - b)).1))
  have hb (a : Plane) : |∫ b, torusPotential η d v l (a - b) ∂n| ≤
      v * rescale d η.autocorr 0 :=
    KPZ.abs_integral_le_const fun b => by
      rw [torusPotential, abs_of_nonneg (hw (a - b)).1]
      exact (hw (a - b)).2
  exact ⟨h0, (le_abs_self _).trans (KPZ.abs_integral_le_const hb)⟩

public theorem pairing_density_error (η : Mollifier) {d : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {h : Height} (hh : IsPeriodic l h) (hm : cellMean l h = 0)
    {s : ℝ} (hs : 0 < s) (x y : Plane) :
    |pairing η d 1 l (maximiser s h x) (maximiser s h y) -
      pairing η d 1 l (freeEndpoint s x) (freeEndpoint s y)| ≤
      2 * rescale d η.autocorr 0 *
        ((∫ z, Real.exp (osc h) * |h z| ∂freeEndpoint s x) +
         (∫ z, Real.exp (osc h) * |h z| ∂freeEndpoint s y)) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let w := torusPotential η d 1 l
  let B := rescale d η.autocorr 0
  let m := maximiser s h x
  let n := maximiser s h y
  let m₀ := freeEndpoint s x
  let n₀ := freeEndpoint s y
  obtain ⟨M, hM⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh
  have prob (z : Plane) := maximiser_probability hs h.continuous.measurable
    (fun z => (le_abs_self _).trans (hM z)) z
  let : IsProbabilityMeasure m := prob x
  let : IsProbabilityMeasure n := prob y
  let : IsProbabilityMeasure m₀ := freeEndpoint_probability hs x
  let : IsProbabilityMeasure n₀ := freeEndpoint_probability hs y
  have hw : Continuous w := moments_continuous_periodized_pairPotential η hd hl
  have hwB (z : Plane) : |w z| ≤ B := by
    obtain ⟨h0, h1⟩ := moments_periodized_pairPotential_bounds η hd
      (show (0 : ℝ) ≤ 1 by norm_num) hl hdl z
    simpa only [w, torusPotential, abs_of_nonneg h0, one_mul, B] using h1
  have hB := (abs_nonneg _).trans (hwB 0)
  have inner_meas (ν : Measure Plane) [IsProbabilityMeasure ν] :
      Measurable (fun z => ∫ u, w (z - u) ∂ν) :=
    ((hw.measurable.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := ν)).measurable
  have inner_bound (ν : Measure Plane) [IsProbabilityMeasure ν] (z : Plane) :
      |∫ u, w (z - u) ∂ν| ≤ B :=
    KPZ.abs_integral_le_const fun _ => hwB _
  have horizontal :
      |pairing η d 1 l m n - pairing η d 1 l m₀ n| ≤
        2 * B * ∫ z, Real.exp (osc h) * |h z| ∂m₀ :=
    density_error_le hl hlt hh hm hs x (inner_meas n) hB (inner_bound n)
  have vertical :
      |pairing η d 1 l m₀ n - pairing η d 1 l m₀ n₀| ≤
        2 * B * ∫ z, Real.exp (osc h) * |h z| ∂n₀ := by
    have hi (ν : Measure Plane) [IsProbabilityMeasure ν] :
        Integrable (fun z => ∫ u, w (z - u) ∂ν) m₀ :=
      Integrable.of_bound (inner_meas ν).aestronglyMeasurable B (ae_of_all _ fun z => by
        simpa only [Real.norm_eq_abs] using inner_bound ν z)
    unfold pairing
    change |(∫ a, ∫ b, w (a - b) ∂n ∂m₀) - ∫ a, ∫ b, w (a - b) ∂n₀ ∂m₀| ≤ _
    rw [← integral_sub (hi n) (hi n₀)]
    apply KPZ.abs_integral_le_const
    intro a
    exact density_error_le hl hlt hh hm hs y
      (hw.measurable.comp (measurable_const.sub measurable_id)) hB (fun _ => hwB _)
  change |pairing η d 1 l m n - pairing η d 1 l m₀ n₀| ≤ _
  rw [← sub_add_sub_cancel (pairing η d 1 l m n) (pairing η d 1 l m₀ n)
    (pairing η d 1 l m₀ n₀), mul_add]
  exact (abs_add_le ..).trans (add_le_add horizontal vertical)

end KPZ.FirstOrder
