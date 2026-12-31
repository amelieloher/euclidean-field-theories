module

public import SigmaModel.Proofs.Bg.Laws.Variation.TotalVariation
public import SigmaModel.Proofs.Entropy.Windows.TV

/-!
# Variation from a fixed comparison law after disintegration

The mixture estimate used in CalResidualAgreement, P2:L4693.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalResidualAgreement

/-- A probability mixture is within a uniform almost-everywhere fibre bound of a fixed law. -/
theorem tv_map_snd_compProd_le {A X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure A) [IsProbabilityMeasure μ] (K : Kernel A X) [IsMarkovKernel K]
    {read : X → Y} (hm : Measurable read) (ν : Measure Y) [IsProbabilityMeasure ν]
    {e : ℝ≥0∞} (h : ∀ᵐ a ∂μ, Bg.tv ((K a).map read) ν ≤ e) :
    Bg.tv ((μ ⊗ₘ K).map (read ∘ Prod.snd)) ν ≤ e := by
  let L := K.map read
  let N := Kernel.const A ν
  have : IsMarkovKernel L := Kernel.IsMarkovKernel.map K hm
  have : IsMarkovKernel N := inferInstanceAs (IsMarkovKernel (Kernel.const A ν))
  have hl : ∀ a, L a = (K a).map read := fun a => Kernel.map_apply _ hm _
  have h₁ : (μ ⊗ₘ K).map (read ∘ Prod.snd) = L ∘ₘ μ := by
    ext E hE
    rw [Measure.map_apply (hm.comp measurable_snd) hE,
      Measure.compProd_apply (hE.preimage (hm.comp measurable_snd)),
      Measure.bind_apply hE L.aemeasurable]
    refine lintegral_congr fun a => ?_
    rw [hl, Measure.map_apply hm hE]
    rfl
  have h₂ : N ∘ₘ μ = ν := by
    ext E hE
    rw [Measure.bind_apply hE N.aemeasurable]
    simp [N]
  rw [h₁, ← h₂]
  refine ((EntropyMixtureTV.proof A Y μ μ L N).1).trans ?_
  calc
    _ ≤ ∫⁻ _ : A, e ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [h] with a ha
      simpa only [hl, N, Kernel.const_apply] using ha
    _ = e := by simp

end SigmaModel.CalResidualAgreement
