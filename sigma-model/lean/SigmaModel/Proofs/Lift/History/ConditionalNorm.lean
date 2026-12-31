module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Conditional contraction from a pushforward and weak set-integral identities (L3844). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LiftHistoryProof

/-- A conditional mean specified on the image space inherits the moment of the original test. -/
theorem weakMean_memLp {Ω T : Type*} [mΩ : MeasurableSpace Ω] [mT : MeasurableSpace T]
    {ν : Measure Ω} [IsFiniteMeasure ν] {e : Ω → T} (he : Measurable e)
    {F : Ω → ℝ} {G : T → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hF : MemLp F p ν)
    (hG : Integrable G (ν.map e))
    (hmean : ∀ S : Set T, MeasurableSet S →
      (∫ t in S, G t ∂ν.map e) = ∫ v in e ⁻¹' S, F v ∂ν) :
    MemLp G p (ν.map e) ∧ eLpNorm G p (ν.map e) ≤ eLpNorm F p ν := by
  let m := mT.comap e
  have hm : m ≤ mΩ := he.comap_le
  have hcomp : Integrable (G ∘ e) ν := hG.comp_measurable he
  have hmeas : AEStronglyMeasurable[m] (G ∘ e) ν := by
    refine ⟨hG.aestronglyMeasurable.mk G ∘ e, ?_, ?_⟩
    · exact hG.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
        (comap_measurable e)
    · exact ae_eq_comp he.aemeasurable hG.aestronglyMeasurable.ae_eq_mk
  have hce : G ∘ e =ᵐ[ν] ν[F | m] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hm (hF.integrable hp)
      (fun _ _ _ => hcomp.integrableOn) _ hmeas
    intro s hs _
    obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    exact (setIntegral_map hS hG.aestronglyMeasurable he.aemeasurable).symm.trans
      (hmean S hS)
  have hLp : MemLp (G ∘ e) p ν := (memLp_congr_ae hce).2 (hF.condExp (m := m) hp)
  refine ⟨(memLp_map_measure_iff hG.aestronglyMeasurable he.aemeasurable).2 hLp, ?_⟩
  rw [eLpNorm_map_measure hG.aestronglyMeasurable he.aemeasurable, eLpNorm_congr_ae hce]
  exact eLpNorm_condExp_le_eLpNorm F hp

end SigmaModel.LiftHistoryProof
