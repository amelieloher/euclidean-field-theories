module

public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation
public import SigmaModel.Statements.Bg.Laws.MaximalCoupling

/-!
# Total variation averaged under a coupling

For GapTrialRecursion, P2:L5933–5949 and P2:L6095–6097. An almost-sure majorant for the
variation of two continuations bounds the variation of their mixtures.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapTrialRecursion

/-- Coupled mixtures inherit the average of any almost-sure bound on the fibre variation. -/
theorem tv_bind_le_of_coupling {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {γ : Measure (X × Y)} (hγ : Bg.IsCoupling μ ν γ)
    {K : X → Measure Z} {L : Y → Measure Z} (hK : Measurable K) (hL : Measurable L)
    {err : X × Y → ℝ≥0∞} (h : ∀ᵐ z ∂γ, Bg.tv (K z.1) (L z.2) ≤ err z) :
    Bg.tv (μ.bind K) (ν.bind L) ≤ ∫⁻ z, err z ∂γ := by
  refine Bg.TotalVariation.le_iff_event.mpr fun A hA => ?_
  have hKA : Measurable (fun x => K x A) := (Measure.measurable_coe hA).comp hK
  have hLA : Measurable (fun y => L y A) := (Measure.measurable_coe hA).comp hL
  rw [Measure.bind_apply hA hK.aemeasurable, Measure.bind_apply hA hL.aemeasurable,
    ← hγ.1, ← hγ.2, lintegral_map hKA measurable_fst, lintegral_map hLA measurable_snd]
  have hF : Measurable (fun z : X × Y => K z.1 A) := hKA.comp measurable_fst
  have hG : Measurable (fun z : X × Y => L z.2 A) := hLA.comp measurable_snd
  constructor
  · rw [← lintegral_add_left hG err]
    exact lintegral_mono_ae (h.mono fun z hz => (Bg.TotalVariation.le_iff_event.mp hz A hA).1)
  · rw [← lintegral_add_left hF err]
    exact lintegral_mono_ae (h.mono fun z hz => (Bg.TotalVariation.le_iff_event.mp hz A hA).2)

end SigmaModel.GapTrialRecursion
