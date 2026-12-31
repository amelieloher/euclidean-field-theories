module

public import KPZ.Proofs.Foundations.LinearField.Cutoff
public import KPZ.Defs.StationaryLinear
import KPZ.Proofs.Foundations.Profile.Periodization
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import KPZ.Proofs.Common.GaussianKernels

/-! Applying the planar heat semigroup term by term to the Fourier series. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations.LinearField

/-- The heat multiplier acts on any absolutely summable character expansion. -/
public theorem heat_flow_hasSum {ι : Type*} [Countable ι] {s : ℝ} (hs : 0 < s)
    {f : Plane → ℝ} (hf : Continuous f) (k : ι → Plane) (c : ι → ℂ)
    (hc : Summable (fun i => ‖c i‖))
    (hseries : ∀ x, HasSum (fun i => c i * character (k i) x) (f x : ℂ))
    (x : Plane) :
    HasSum (fun i => (Real.exp (-s * ‖k i‖ ^ 2 / 2) : ℂ) * c i * character (k i) x)
      (heatFlow s f x : ℂ) := by
  let F (i : ι) (y : Plane) := (heatKernel s y : ℂ) * (c i * character (k i) (x - y))
  have hi := KPZ.integrable_heatKernel hs
  have hnon (y : Plane) : 0 ≤ heatKernel s y := by unfold heatKernel; positivity
  have hn (i : ι) (y : Plane) : ‖F i y‖ = heatKernel s y * ‖c i‖ := by
    simp [F, norm_character, Real.norm_of_nonneg (hnon y)]
  have hFi (i : ι) : Integrable (F i) := by
    refine (hi.mul_const ‖c i‖).mono' ?_ (Filter.Eventually.of_forall fun y => (hn i y).le)
    have hh : Continuous (heatKernel s) := by unfold heatKernel; fun_prop
    have hc' : Continuous (fun y : Plane => character (k i) (x - y)) :=
      (continuous_character _).comp (continuous_const.sub continuous_id)
    exact ((Complex.continuous_ofReal.comp hh).mul (continuous_const.mul hc')).aestronglyMeasurable
  have hsum : Summable (fun i => ∫ y, ‖F i y‖) := by
    simp_rw [hn, integral_mul_const]
    exact hc.mul_left _
  have hval (y : Plane) : (∑' i, F i y) = (heatKernel s y : ℂ) * (f (x - y) : ℂ) :=
    ((hseries (x - y)).mul_left _).tsum_eq
  have hint (i : ι) :
      ∫ y, F i y = (Real.exp (-s * ‖k i‖ ^ 2 / 2) : ℂ) * c i * character (k i) x := by
    have he (y : Plane) : F i y = (c i * character (k i) x) *
        ((heatKernel s y : ℂ) * character (-k i) y) := by
      dsimp only [F]
      rw [character_sub]
      ring
    simp_rw [he, integral_const_mul, heat_transform hs]
    ring
  have H := hasSum_integral_of_summable_integral_norm hFi hsum
  simp_rw [hval, hint] at H
  have hcast : (∫ y, (heatKernel s y : ℂ) * (f (x - y) : ℂ)) =
      (heatFlow s f x : ℂ) := by
    have hb (z : Plane) : |f z| ≤ ∑' i, ‖c i‖ := by
      have hh := norm_tsum_le_tsum_norm (f := fun i => c i * character (k i) z)
        (by simpa only [norm_mul, norm_character, mul_one] using hc)
      rw [(hseries z).tsum_eq, Complex.norm_real, Real.norm_eq_abs] at hh
      simpa only [norm_mul, norm_character, mul_one] using hh
    have hreal : Integrable (fun y => heatKernel s y * f (x - y)) := by
      refine (hi.mul_const (∑' i, ‖c i‖)).mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
      · have hh : Continuous (heatKernel s) := by unfold heatKernel; fun_prop
        exact (hh.mul (hf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      · rw [norm_mul, Real.norm_of_nonneg (hnon y), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hb _) (hnon y)
    rw [heatFlow, ite_eq_left hs]
    simp_rw [← Complex.ofReal_mul]
    exact Complex.ofRealCLM.integral_comp_comm hreal
  rwa [hcast] at H

/-- After removing the zero mode, each remaining mode is damped by the heat flow. -/
public theorem centered_heat_hasSum (η : Mollifier) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) {s : ℝ} (hs : 0 < s) (x : Plane) :
    HasSum (fun m : Fin 2 → ℤ => if m = 0 then 0 else
        (Real.exp (-s * ‖angularFrequency l m‖ ^ 2 / 2) : ℂ) *
          (cutoffCoefficient η d l m : ℂ) * character (angularFrequency l m) x)
      ((heatFlow s (periodize l (rescale d η)) x - (l.toReal ^ 2)⁻¹ : ℝ) : ℂ) := by
  classical
  have hl₀ : 0 < l := lt_of_lt_of_le zero_lt_one hl
  have hf : Continuous (periodize l (rescale d η)) :=
    (KPZ.Foundations.Profile.contDiff_periodize hl₀
      (KPZ.Foundations.Profile.contDiff_rescale η d)
      (fun _ => KPZ.Foundations.Profile.rescale_vanishes η hd)).continuous
  have hc : Summable (fun m => ‖(cutoffCoefficient η d l m : ℂ)‖) := by
    simpa only [pow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs] using
      summable_cutoff η hd hl₀ hlt 0
  have hh := heat_flow_hasSum hs hf (angularFrequency l) (fun m => (cutoffCoefficient η d l m : ℂ))
    hc (cutoff_fourier_series η hd hd₁ hl hlt) x
  let z : ℂ := ((l.toReal ^ 2)⁻¹ : ℝ)
  have hzero : (Real.exp (-s * ‖angularFrequency l 0‖ ^ 2 / 2) : ℂ) *
      (cutoffCoefficient η d l 0 : ℂ) * character (angularFrequency l 0) x = z := by
    simp [z, frequency_zero, character, cutoffCoefficient, cosineTransform, η.integral_eq_one]
  rw [Complex.ofReal_sub]
  refine (hh.sub (hasSum_ite_eq (0 : Fin 2 → ℤ) z)).congr_fun fun m => ?_
  by_cases hm : m = 0
  · subst m
    simp only [ite_true, hzero, sub_self]
  · simp [hm]

end KPZ.Foundations.LinearField
