module

public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of maximiser averages

For smoothing times near a positive limit and heights bounded above, the numerators of the
maximiser densities in (2.3) are bounded by a fixed multiple of a Gaussian density.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.HelfferSjostrand.Source

open Foundations.HeightHeat

private theorem heat_kernel_domination {s r : ℝ} (hs : 0 < s) (hr₁ : s / 2 ≤ r)
    (hr₂ : r ≤ 2 * s) (y : Plane) : heatKernel r y ≤ 4 * heatKernel (2 * s) y := by
  have hr : 0 < r := (half_pos hs).trans_le hr₁
  unfold heatKernel
  have hp : 0 < 2 * Real.pi := by positivity
  have hm : 0 < (2 * Real.pi * r) := by positivity
  have hm' : 0 < (2 * Real.pi * (2 * s)) := by positivity
  rw [← mul_assoc]
  apply mul_le_mul
  · rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hm hm']
    nlinarith only [mul_le_mul_of_nonneg_left hr₁ hp.le]
  · apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * r) (by positivity : 0 < 2 * (2 * s))]
    have h := mul_le_mul_of_nonpos_left hr₂ (neg_nonpos.mpr (sq_nonneg ‖y‖))
    linarith only [h]
  · positivity
  · positivity

/-- Integrals of uniformly bounded tests against the maximisers converge when the tests and heights
converge pointwise, the heights are bounded above, and the smoothing times tend to a positive limit.
-/
public theorem maximiser_integral_tendsto {s : ℝ} (hs : 0 < s) {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (hrs : Tendsto r atTop (𝓝 s))
    {h : Height} {H : ℕ → Height} {B : ℝ}
    (hH : ∀ᶠ n in atTop, ∀ x, H n x ≤ B) (hh : ∀ x, h x ≤ B)
    (hlim : ∀ x, Tendsto (fun n => H n x) atTop (𝓝 (h x)))
    {f : Plane → ℝ} {F : ℕ → Plane → ℝ} {C : ℝ}
    (hFm : ∀ n, Measurable (F n)) (hFb : ∀ n x, |F n x| ≤ C)
    (hFlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ y, F n y ∂maximiser (r n) (H n) 0) atTop
      (𝓝 (∫ y, f y ∂maximiser s h 0)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hFb 0 0)
  have hnear : ∀ᶠ n in atTop, r n ∈ Ioo (s / 2) (2 * s) :=
    hrs (Ioo_mem_nhds (by linarith only [hs]) (by linarith only [hs]))
  have hK (y : Plane) : Tendsto (fun n => heatKernel (r n) (-y)) atTop
      (𝓝 (heatKernel s (-y))) := by
    have hc : ContinuousAt (fun t => heatKernel t (-y)) s := by
      unfold heatKernel
      apply ContinuousAt.mul
      · simp_rw [← one_div]
        exact continuousAt_const.div (show ContinuousAt (fun t : ℝ => 2 * Real.pi * t) s
          from by fun_prop) (by positivity)
      · apply Real.continuous_exp.continuousAt.comp
        exact continuousAt_const.div (show ContinuousAt (fun t : ℝ => 2 * t) s from by fun_prop)
          (by positivity)
    exact hc.tendsto.comp hrs
  have hN : Tendsto (fun n => heatAverage (r n) (fun y => F n y * Real.exp (H n y)) 0)
      atTop (𝓝 (heatAverage s (fun y => f y * Real.exp (h y)) 0)) := by
    unfold heatAverage
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => heatKernel (2 * s) (-y) * (4 * C * Real.exp B)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun n => ?_
      have hk : Continuous (fun y : Plane => heatKernel (r n) (0 - y)) := by
        unfold heatKernel
        fun_prop
      exact (hk.measurable.mul ((hFm n).mul (H n).continuous.measurable.exp)).aestronglyMeasurable
    · filter_upwards [hH, hnear] with n hn hn'
      refine ae_of_all _ fun y => ?_
      rw [zero_sub, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (kernel_pos (hr n) _), abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ (4 * heatKernel (2 * s) (-y)) * (C * Real.exp B) :=
          mul_le_mul (heat_kernel_domination hs hn'.1.le hn'.2.le _)
            (mul_le_mul (hFb n y) (Real.exp_le_exp.mpr (hn y)) (Real.exp_pos _).le hC)
            (by positivity) (mul_nonneg (by norm_num) (kernel_pos (by positivity) _).le)
        _ = _ := by ring
    · simpa only [zero_sub] using (kernel_integrable (show 0 < 2 * s by positivity) 0).mul_const
        (4 * C * Real.exp B)
    · exact ae_of_all _ fun y => by
        simpa only [zero_sub, Function.comp_apply] using
          (hK y).mul ((hFlim y).mul (Real.continuous_exp.continuousAt.tendsto.comp (hlim y)))
  have hZ : Tendsto (fun n => heatAverage (r n) (fun y => Real.exp (H n y)) 0)
      atTop (𝓝 (heatAverage s (fun y => Real.exp (h y)) 0)) := by
    unfold heatAverage
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => heatKernel (2 * s) (-y) * (4 * Real.exp B)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n =>
        ((show Continuous (fun y : Plane => heatKernel (r n) (0 - y)) from by
          unfold heatKernel
          fun_prop).measurable.mul (H n).continuous.measurable.exp).aestronglyMeasurable
    · filter_upwards [hH, hnear] with n hn hn'
      refine ae_of_all _ fun y => ?_
      rw [zero_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (kernel_pos (hr n) _),
        abs_of_pos (Real.exp_pos _)]
      calc
        _ ≤ (4 * heatKernel (2 * s) (-y)) * Real.exp B :=
          mul_le_mul (heat_kernel_domination hs hn'.1.le hn'.2.le _)
            (Real.exp_le_exp.mpr (hn y)) (Real.exp_pos _).le
            (mul_nonneg (by norm_num) (kernel_pos (by positivity) _).le)
        _ = _ := by ring
    · simpa only [zero_sub] using (kernel_integrable (show 0 < 2 * s by positivity) 0).mul_const
        (4 * Real.exp B)
    · exact ae_of_all _ fun y => by
        simpa only [zero_sub, Function.comp_apply] using
          (hK y).mul (Real.continuous_exp.continuousAt.tendsto.comp (hlim y))
  have hp := average_pos hs h.continuous.measurable hh 0
  rw [maximiser_integral_eq hs h.continuous.measurable 0 hp]
  refine (hN.div hZ hp.ne').congr' (hH.mono fun n hn => ?_)
  exact (maximiser_integral_eq (hr n) (H n).continuous.measurable 0
    (average_pos (hr n) (H n).continuous.measurable hn 0) (F n)).symm

end KPZ.HelfferSjostrand.Source
