module

public import Mathlib.Probability.Kernel.Composition.Prod

/-! Measurable replacement of a coupling's second sample, used at L3830–L3835. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SigmaModel.LiftResampleSteps

private theorem paramMap {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (κ : Kernel Ω X) [IsMarkovKernel κ] (F : Ω × X → Y)
    (hF : Measurable F) :
    ∃ κ' : Kernel Ω Y, IsMarkovKernel κ' ∧
      ∀ p, κ' p = (κ p).map (fun x => F (p, x)) := by
  let κ' := (Kernel.id.prod κ).map F
  refine ⟨κ', Kernel.IsMarkovKernel.map _ hF, fun p => ?_⟩
  ext s hs
  rw [Kernel.map_apply _ hF, Measure.map_apply hF hs]
  rw [Kernel.id_prod_apply' κ p (hs.preimage hF)]
  have hmp : Measurable (fun x => F (p, x)) := hF.comp measurable_prodMk_left
  rw [Measure.map_apply hmp hs]
  rfl


/-- Replace the second sample by a measurable function of the first on a measurable
parameter event, retaining the first marginal and the original joint law off that event. -/
theorem replace_second {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (κ : Kernel Ω (X × X)) [IsMarkovKernel κ] (G : Set Ω) (hG : MeasurableSet G)
    (r : Ω × X → X) (hr : Measurable r) :
    ∃ κ' : Kernel Ω (X × X), IsMarkovKernel κ' ∧ ∀ p,
      (p ∈ G → κ' p = ((κ p).map Prod.fst).map (fun x => (x, r (p, x)))) ∧
      (p ∉ G → κ' p = κ p) := by
  classical
  let F₀ : Ω × (X × X) → X × X := fun z => (z.2.1, r (z.1, z.2.1))
  let F : Ω × (X × X) → X × X := (Prod.fst ⁻¹' G).piecewise F₀ Prod.snd
  have h₀ : Measurable F₀ := (measurable_fst.comp measurable_snd).prodMk
    (hr.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hF : Measurable F := h₀.piecewise (hG.preimage measurable_fst) measurable_snd
  obtain ⟨κ', hκ', hmap⟩ := paramMap κ F hF
  refine ⟨κ', hκ', fun p => ⟨?_, ?_⟩⟩
  · intro hp
    rw [hmap, Measure.map_map]
    · congr 1
      funext z
      simp [F, F₀, hp]
    · exact measurable_id.prodMk (hr.comp measurable_prodMk_left)
    · exact measurable_fst
  · intro hp
    rw [hmap]
    simp [F, hp]

end SigmaModel.LiftResampleSteps
