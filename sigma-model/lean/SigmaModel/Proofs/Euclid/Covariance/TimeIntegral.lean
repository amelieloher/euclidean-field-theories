module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Time-space integrability from stationary second moments and exponential decay
Used in EuclidCovarianceIdentity, P2:L2621–2624.
-/

public section

open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal

namespace SigmaModel.EuclidCovariance

noncomputable section

theorem integrated_noise_norm {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (μ : Measure E) (ν : Measure Ω) [SFinite μ] [SFinite ν]
    (K : E × Ω → ℝ) (hK : Integrable K (μ.prod ν)) :
    Integrable (fun z => ∫ ξ, K (z,ξ) ∂ν) μ ∧
      (∫ z, ‖∫ ξ, K (z,ξ) ∂ν‖ ∂μ) ≤ ∫ p, ‖K p‖ ∂μ.prod ν := by
  have h := hK.integral_prod_left
  refine ⟨h,?_⟩
  rw [integral_prod _ hK.norm]
  exact integral_mono h.norm hK.norm.integral_prod_left fun _ => norm_integral_le_integral_norm _

theorem time_integrable_of_decay {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [SFinite μ] (q : ℝ → E → ℝ) (hq : Measurable (Function.uncurry q))
    (a C : ℝ) (ha : a < 0)
    (h : ∀ t, 0 < t →
      Integrable (q t) μ ∧ (∫ z, ‖q t z‖ ∂μ) ≤ C * Real.exp (a*t)) :
    Integrable (Function.uncurry q) ((volume.restrict (Ioi 0)).prod μ) := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  apply (integrable_prod_iff hq.aestronglyMeasurable).mpr
  have ht : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  refine ⟨ht.mono fun t ht => (h t ht).1, ?_⟩
  have hi : Integrable (fun t => C * Real.exp (a*t)) ν :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul C
  apply hi.mono'
    (hq.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable)
  filter_upwards [ht] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (h t ht).2

end

end SigmaModel.EuclidCovariance
