module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Normalized densities and parameter integration for P2:L926–931, L1787–1797. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

theorem probability_withDensity_integral {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {f : A → ℝ} (hi : Integrable f μ) (hn : 0 ≤ᵐ[μ] f)
    (hp : 0 < ∫ x, f x ∂μ) :
    IsProbabilityMeasure
      (μ.withDensity fun x => ENNReal.ofReal (f x / ∫ y, f y ∂μ)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (hn.mono fun x hx => div_nonneg hx hp.le), integral_div,
    div_self hp.ne', ENNReal.ofReal_one]

theorem finite_withDensity_of_integrable {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {f : A → ℝ} (hi : Integrable f μ) (hn : 0 ≤ᵐ[μ] f) :
    IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (f x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn]
  exact ENNReal.ofReal_lt_top

theorem measurable_density_map_apply {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure B} [SFinite μ] {f : A × B → ℝ≥0∞} {T : A × B → C}
    (hf : Measurable f) (hT : Measurable T) {s : Set C} (hs : MeasurableSet s) :
    Measurable (fun a => ((μ.withDensity fun b => f (a, b)).map
      (fun b => T (a, b))) s) := by
  have hm := (hf.indicator (hs.preimage hT)).lintegral_prod_right' (ν := μ)
  convert hm using 1
  funext a
  have ht : Measurable (fun b => T (a, b)) := hT.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply ht hs, withDensity_apply _ (hs.preimage ht), ← lintegral_indicator]
  · rfl
  · exact hs.preimage ht

end SigmaModel
