module

public import KPZ.Statements.Foundations.GeneralProbability
import KPZ.Proofs.Foundations.Probability.Freezing
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Conditional moments for an exterior-measurable list

When the tests are measurable in an independent sigma-algebra, conditioning on
the exterior freezes the list in both moments of the sum
(Step 4 of the proof of Lemma 9.10).
-/

open Filter MeasureTheory ProbabilityTheory Set

namespace KPZ.LocalTest

/-- Countably many measurable sections selected by measurable fibres give a measurable function. -/
public theorem measurable_countable_choice {Ω E α : Type*} [H : MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace α] {ι : Type*} [Countable ι]
    (K : Ω → ι) (hK : ∀ F, MeasurableSet {ω | K ω = F})
    (G : ι → E → α) (hG : ∀ F, Measurable (G F)) :
    Measurable (fun p : Ω × E => G (K p.1) p.2) := by
  intro s hs
  have he : (fun p : Ω × E => G (K p.1) p.2) ⁻¹' s =
      ⋃ F : ι, {ω | K ω = F} ×ˢ (G F ⁻¹' s) := by
    ext p
    constructor
    · exact fun hp => mem_iUnion.2 ⟨K p.1, rfl, hp⟩
    · intro hp
      obtain ⟨F, hF, hx⟩ := mem_iUnion.1 hp
      change K p.1 = F at hF
      change G (K p.1) p.2 ∈ s
      rw [hF]
      exact hx
  rw [he]
  exact MeasurableSet.iUnion fun F => (hK F).prod (hG F hs)

/-- Conditional expectation of a bounded, countably indexed family chosen by the exterior. -/
public theorem condExp_frozen_family {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H N : MeasurableSpace Ω} (hH : H ≤ mΩ) (hN : N ≤ mΩ)
    (hind : Indep H N P) {ι : Type*} [Countable ι] (K : Ω → ι)
    (hK : ∀ F, MeasurableSet[H] {ω | K ω = F})
    (G : ι → Ω → ℝ) (hG : ∀ F, Measurable[N] (G F))
    (hI : Integrable (fun ω => G (K ω) ω) P) :
    condExp H P (fun ω => G (K ω) ω) =ᵐ[P] fun ω => ∫ y, G (K ω) y ∂P := by
  let Y : Ω → Ω := id
  have hY : @Measurable Ω Ω mΩ N Y := measurable_id.mono hN le_rfl
  let ν : @Measure Ω N := @Measure.map Ω Ω mΩ N Y P
  have hind' : Indep H (N.comap Y) P := by simpa only [Y, MeasurableSpace.comap_id] using hind
  let Φ := fun p : Ω × Ω => G (K p.1) p.2
  have hΦ : Measurable[H.prod N] Φ := @measurable_countable_choice Ω Ω ℝ H N _ _ _ K hK G hG
  have hc := (@Foundations.freezing Ω Ω mΩ N P _ Y hY ν rfl H hH hind').2 Φ hΦ hI
  refine hc.trans (Eventually.of_forall fun ω => ?_)
  exact integral_map hY.aemeasurable (hG (K ω)).aestronglyMeasurable

end KPZ.LocalTest
