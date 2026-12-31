module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Differentiation of a dominated scalar integral on a convex time interval
Used for EuclidFlowInvariant (P2:L2570, L2616).
-/

public section

open MeasureTheory Set Filter

namespace SigmaModel.EuclidHeatTools

/-- A uniform integrable bound on the pointwise derivative allows differentiation
under the integral, including at endpoints of the interval. -/
theorem hasDerivWithinAt_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F D : ℝ → Ω → ℝ} {s : Set ℝ} (hs : Convex ℝ s) {t : ℝ} (ht : t ∈ s)
    (hF : ∀ u ∈ s, Integrable (F u) μ)
    (hD : ∀ x u, u ∈ s → HasDerivWithinAt (fun v => F v x) (D u x) s u)
    {B : Ω → ℝ} (hB : Integrable B μ)
    (hbound : ∀ x u, u ∈ s → ‖D u x‖ ≤ B x) :
    HasDerivWithinAt (fun u => ∫ x, F u x ∂μ) (∫ x, D t x ∂μ) s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have he : ∀ᶠ u in nhdsWithin t (s \ {t}), u ∈ s \ {t} := self_mem_nhdsWithin
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (F := fun u x => slope (fun v => F v x) t u) (f := D t) B
    (he.mono fun u hu => by
      simp only [slope_def_field]
      exact (((hF u hu.1).sub (hF t ht)).div_const _).aestronglyMeasurable)
    (he.mono fun u hu => Filter.Eventually.of_forall fun x => by
      rw [slope_def_field, norm_div]
      have hne : u ≠ t := by simpa using hu.2
      rw [div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
      exact hs.norm_image_sub_le_of_norm_hasDerivWithin_le
        (hD x) (hbound x) ht hu.1)
    hB (Filter.Eventually.of_forall fun x =>
      hasDerivWithinAt_iff_tendsto_slope.mp (hD x t ht))
  apply hlim.congr'
  filter_upwards [he] with u hu
  simp only [slope_def_field, integral_div, integral_sub (hF u hu.1) (hF t ht)]

end SigmaModel.EuclidHeatTools
