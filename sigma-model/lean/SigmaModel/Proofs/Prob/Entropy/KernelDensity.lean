module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Common-base kernel densities (P2:L5870–5873)
Identify the joint and mixture densities by Fubini.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ProbEntropy

variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y]

theorem joint_density (μ : Measure U) [SFinite μ]
    (ρ : Measure Y) [SFinite ρ] (K : Kernel U Y) [IsSFiniteKernel K]
    (p : U × Y → ℝ) (hp : Measurable p)
    (hK : ∀ u, K u = ρ.withDensity fun y => ENNReal.ofReal (p (u,y))) :
    μ ⊗ₘ K = (μ.prod ρ).withDensity fun z => ENNReal.ofReal (p z) := by
  ext s hs
  rw [Measure.compProd_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hp.ennreal_ofReal.indicator hs).aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [hK, withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs)]
  rfl

theorem mixture_density (μ : Measure U) [SFinite μ]
    (ρ : Measure Y) [SFinite ρ] (K : Kernel U Y) [IsSFiniteKernel K]
    (p : U × Y → ℝ) (hp : Measurable p) (hp' : ∀ z, 0 ≤ p z)
    (hpi : ∀ y, Integrable (fun u => p (u,y)) μ)
    (hK : ∀ u, K u = ρ.withDensity fun y => ENNReal.ofReal (p (u,y))) :
    μ.bind K = ρ.withDensity fun y => ENNReal.ofReal (∫ u, p (u,y) ∂μ) := by
  ext s hs
  rw [← Measure.snd_compProd, Measure.snd, Measure.map_apply measurable_snd hs,
    joint_density μ ρ K p hp hK, withDensity_apply _ (measurable_snd hs),
    ← lintegral_indicator (measurable_snd hs),
    lintegral_prod_symm _ (hp.ennreal_ofReal.indicator (measurable_snd hs)).aemeasurable,
    withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ s
  · simpa [hy] using (ofReal_integral_eq_lintegral_ofReal (hpi y)
      (Filter.Eventually.of_forall fun u => hp' (u,y))).symm
  · simp [hy]

end SigmaModel.ProbEntropy
