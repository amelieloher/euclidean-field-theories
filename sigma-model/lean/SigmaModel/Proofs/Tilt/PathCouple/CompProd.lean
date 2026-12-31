module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Two facts on the composition of a measure with a kernel, for `TiltPathCouple`
(P2:L5615–5621, L5668–5675)

They have no hypothesis of the descent.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.TiltPathCouple

/-- The joint law of a function of the state and a draw from a kernel which reads the state
through that function. -/
theorem map_prodMap_compProd_comap {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure Ω) [IsFiniteMeasure μ] (K : Kernel α β) [IsSFiniteKernel K]
    {f : Ω → α} (hf : Measurable f) :
    (μ ⊗ₘ K.comap f hf).map (Prod.map f id) = μ.map f ⊗ₘ K := by
  have hm : Measurable (Prod.map f (id : β → β)) := hf.prodMap measurable_id
  ext A hA
  rw [Measure.map_apply hm hA, Measure.compProd_apply (hm hA), Measure.compProd_apply hA,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hf]
  rfl

/-- A map which keeps `g` of the old state keeps the law of `g` under one draw of a Markov
kernel. -/
theorem map_map_compProd_of_eq {Ω β α : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace α] (μ : Measure Ω) [IsFiniteMeasure μ] (K : Kernel Ω β) [IsMarkovKernel K]
    {U : Ω × β → Ω} (hU : Measurable U) {g : Ω → α} (hg : Measurable g)
    (h : ∀ p, g (U p) = g p.1) : ((μ ⊗ₘ K).map U).map g = μ.map g := by
  have he : g ∘ U = g ∘ Prod.fst := funext h
  rw [Measure.map_map hg hU, he, ← Measure.map_map hg measurable_fst, ← Measure.fst,
    Measure.fst_compProd]

end SigmaModel.TiltPathCouple
