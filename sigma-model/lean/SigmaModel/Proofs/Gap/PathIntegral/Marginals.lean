module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Integrating dominated path marginals for GapPathIntegral, P2:L6225–6228
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapPathIntegral

/-- A bound on almost every marginal controls the integral over samples and parameters. -/
theorem lintegral_comp_sections_le {S T Q : Type*}
    [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Q]
    {P : Measure S} {μ : Measure T} [SFinite P] [SFinite μ]
    {ν : Measure Q} {y : S × T → Q} (hy : Measurable y)
    {φ : Q → ℝ≥0∞} (hφ : Measurable φ) {c : ℝ≥0∞}
    (hdom : ∀ᵐ t ∂μ, P.map (fun p => y (p, t)) ≤ c • ν) :
    (∫⁻ p, ∫⁻ t, φ (y (p, t)) ∂μ ∂P) ≤ c * (∫⁻ q, φ q ∂ν) * μ Set.univ := by
  rw [lintegral_lintegral_swap (f := fun p t => φ (y (p, t))) (hφ.comp hy).aemeasurable,
    ← lintegral_const]
  refine lintegral_mono_ae (hdom.mono fun t ht => ?_)
  have hyt : Measurable (fun p => y (p, t)) :=
    hy.comp (measurable_id.prodMk measurable_const)
  rw [← lintegral_map hφ hyt]
  calc
    (∫⁻ q, φ q ∂P.map (fun p => y (p, t))) ≤ ∫⁻ q, φ q ∂c • ν :=
      lintegral_mono' ht le_rfl
    _ = c * (∫⁻ q, φ q ∂ν) := lintegral_smul_measure c φ

end SigmaModel.GapPathIntegral
