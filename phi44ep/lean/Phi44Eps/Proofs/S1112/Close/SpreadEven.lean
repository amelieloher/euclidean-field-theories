module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint

/-!
# The measure `𝒩_{s,r}` is even

Paper `paper/phi44eps.tex`, line 4411. If all `𝒫_t` are even, then so is `∫_s^r 𝒫_t * Q_t dt/t`, and so are its convolution powers and the exponential series.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.ClosePoints

private theorem spreadDensity_even {ε s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (he : ∀ t : ℝ, 0 < t → IsEvenMeasure (fixedCutCov ε t)) (x : Space) :
    spreadDensity ε s r (-x) = spreadDensity ε s r x := by
  rw [spreadDensity, spreadDensity, intervalIntegral.integral_of_le hsr, intervalIntegral.integral_of_le hsr]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have hc : Continuous fun y : Space => cutDensity ε t (-x - y) := by unfold cutDensity spaceHeatKernel; fun_prop
  have h1 : ∫ y, cutDensity ε t (-x - y) ∂(fixedCutCov ε t).map (fun y => -y) = ∫ y, cutDensity ε t (-x - -y) ∂fixedCutCov ε t := integral_map (by fun_prop) hc.aestronglyMeasurable
  rw [show (fixedCutCov ε t).map (fun y => -y) = fixedCutCov ε t from he t (hs.trans ht.1)] at h1
  have h2 (y : Space) : cutDensity ε t (-x - -y) = cutDensity ε t (x - y) := by
    rw [cutDensity, cutDensity, spaceHeatKernel, spaceHeatKernel, ← neg_sub', norm_neg]
  simp only [h1, h2]

private theorem withDensity_even {f : Space → ℝ} (h : ∀ x, f (-x) = f x) : IsEvenMeasure ((volume : Measure Space).withDensity fun x => ENNReal.ofReal (f x)) := by
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply measurable_neg hS, withDensity_apply _ (measurable_neg hS), withDensity_apply _ hS, ← lintegral_indicator (measurable_neg hS), ← lintegral_indicator hS,
    ← lintegral_neg_eq_self (S.indicator fun x => ENNReal.ofReal (f x))]
  refine lintegral_congr fun x => ?_
  by_cases hx : -x ∈ S
  · rw [indicator_of_mem (show x ∈ (fun x => -x) ⁻¹' S from hx), indicator_of_mem hx, h]
  · rw [indicator_of_notMem (show x ∉ (fun x => -x) ⁻¹' S from hx), indicator_of_notMem hx]

private theorem convPow_even (μ : Measure Space) [SFinite μ] (h : IsEvenMeasure μ) (j : ℕ) : SFinite (convPow μ j) ∧ IsEvenMeasure (convPow μ j) := by
  induction j with
  | zero => exact ⟨inferInstanceAs (SFinite (Measure.dirac 0)), by simp [IsEvenMeasure, convPow, Measure.map_dirac' measurable_neg]⟩
  | succ j ih =>
    have := ih.1
    refine ⟨inferInstanceAs (SFinite ((convPow μ j).conv μ)), ?_⟩
    have h1 := Measure.map_conv_addMonoidHom (μ := convPow μ j) (ν := μ) (negAddMonoidHom : Space →+ Space) measurable_neg
    have h2 : (convPow μ j).map (negAddMonoidHom : Space →+ Space) = convPow μ j := ih.2
    have h3 : μ.map (negAddMonoidHom : Space →+ Space) = μ := h
    rw [h2, h3] at h1
    exact h1

theorem spreadLaw_even {ε s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (he : ∀ t : ℝ, 0 < t → IsEvenMeasure (fixedCutCov ε t)) : IsEvenMeasure (spreadLaw ε s r) := by
  have h (j : ℕ) := (convPow_even _ (withDensity_even (spreadDensity_even hs hsr he)) j).2
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply measurable_neg hS, spreadLaw, Measure.sum_apply _ (measurable_neg hS), Measure.sum_apply _ hS]
  refine tsum_congr fun j => ?_
  have h1 := congrArg (fun ν : Measure Space => ν S) (h j)
  simp only [Measure.map_apply measurable_neg hS] at h1
  rw [Measure.smul_apply, Measure.smul_apply, h1]

end Phi44Eps.Proofs.ClosePoints
