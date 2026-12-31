module

public import KPZ.Defs.ValueAlong
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Integral

/-!
# Normalization of the tilted heat kernel

The planar density in Section 2.1 is normalized by the positive heat average.
Gaussian integrability uses Mathlib's Euclidean Gaussian integral API.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations.HeightHeat

theorem kernel_pos {s : ℝ} (hs : 0 < s) (x : Plane) : 0 < heatKernel s x := by
  unfold heatKernel
  positivity

theorem integrable_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Plane => Real.exp (-b * ‖x‖ ^ 2)) := by
  have hc : 0 < (b : ℂ).re := by simpa only [Complex.ofReal_re] using hb
  have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hc 0 (0 : Plane)).re
  simpa only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_neg, RCLike.re_eq_complex_re, Complex.exp_ofReal_re] using hg

theorem kernel_integrable {s : ℝ} (hs : 0 < s) (x : Plane) :
    Integrable (fun y => heatKernel s (x - y)) := by
  have hb : 0 < (2 * s)⁻¹ := by positivity
  have hi : Integrable (heatKernel s) := by
    convert (integrable_gaussian hb).const_mul ((2 * Real.pi * s)⁻¹) using 1
    ext z
    simp only [heatKernel]
    congr 2
    ring
  simpa only [← norm_neg (x - _), neg_sub, heatKernel] using hi.comp_sub_right x

theorem average_integrable {s : ℝ} (hs : 0 < s) {h : Plane → ℝ} (hm : Measurable h)
    {C : ℝ} (hb : ∀ y, h y ≤ C) (x : Plane) :
    Integrable (fun y => heatKernel s (x - y) * Real.exp (h y)) := by
  refine ((kernel_integrable hs x).mul_const (Real.exp C)).mono'
    (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun y => ?_)
  · unfold heatKernel
    fun_prop
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [kernel_pos hs (x - y)])]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hb y)) (kernel_pos hs _).le

theorem average_pos {s : ℝ} (hs : 0 < s) {h : Plane → ℝ} (hm : Measurable h)
    {C : ℝ} (hb : ∀ y, h y ≤ C) (x : Plane) :
    0 < ∫ y, heatKernel s (x - y) * Real.exp (h y) := by
  have hp (y : Plane) := mul_pos (kernel_pos hs (x - y)) (Real.exp_pos (h y))
  refine (integral_pos_iff_support_of_nonneg (fun y => (hp y).le)
    (average_integrable hs hm hb x)).mpr ?_
  have hsupport : Function.support (fun y => heatKernel s (x - y) * Real.exp (h y)) =
      Set.univ := Set.eq_univ_of_forall (fun y => (hp y).ne')
  rw [hsupport]
  simp

theorem maximiser_probability {s : ℝ} (hs : 0 < s) {h : Plane → ℝ} (hm : Measurable h)
    {C : ℝ} (hb : ∀ y, h y ≤ C) (x : Plane) :
    IsProbabilityMeasure (maximiser s h x) := by
  let Z := ∫ y, heatKernel s (x - y) * Real.exp (h y)
  have hp : 0 < Z := average_pos hs hm hb x
  have hd (y : Plane) : heatKernel s (x - y) * Real.exp (h y - smoothedHeight s h x) =
      (heatKernel s (x - y) * Real.exp (h y)) / Z := by
    rw [smoothedHeight, Real.exp_sub, Real.exp_log hp]
    ring
  constructor
  rw [maximiser, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [hd]
  rw [← ofReal_integral_eq_lintegral_ofReal ((average_integrable hs hm hb x).div_const Z)
    (ae_of_all _ fun y => div_nonneg
      (mul_nonneg (kernel_pos hs _).le (Real.exp_pos _).le) hp.le),
    integral_div, div_self hp.ne', ENNReal.ofReal_one]

end KPZ.Foundations.HeightHeat
