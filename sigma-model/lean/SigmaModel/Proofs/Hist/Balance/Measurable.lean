module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Measurability on sigma and sum types, and of finite folds

General lemmas, used for u.hist.balance (P2:L2054–2058) on the space of marked words.
-/

public section

namespace SigmaModel.HistBalance

/-- A function on a sigma type is measurable if it is so on every fibre. -/
theorem measurable_sigma_domain {ι β : Type*} {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)]
    [MeasurableSpace β] {f : Sigma γ → β} (h : ∀ i, Measurable fun x => f ⟨i, x⟩) :
    Measurable f := fun _ ht =>
  MeasurableSpace.measurableSet_iInf.2 fun i => h i ht

/-- The inclusion of a fibre into a sigma type is a measurable embedding. -/
theorem measurableEmbedding_sigmaMk {ι : Type*} {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)]
    (i : ι) : MeasurableEmbedding (Sigma.mk i : γ i → Sigma γ) where
  injective := sigma_mk_injective
  measurable := fun _ ht => MeasurableSpace.measurableSet_iInf.1 ht i
  measurableSet_image' := fun {s} hs => by
    refine MeasurableSpace.measurableSet_iInf.2 fun j => ?_
    change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s))
    by_cases h : j = i
    · subst h
      rwa [sigma_mk_injective.preimage_image]
    · rw [Set.preimage_image_sigmaMk_of_ne h]
      exact MeasurableSet.empty

/-- Measurability on a product with a countable sigma type on the left. -/
theorem measurable_sigma_prod {ι α β : Type*} [Countable ι] {γ : ι → Type*}
    [∀ i, MeasurableSpace (γ i)] [MeasurableSpace α] [MeasurableSpace β]
    {f : Sigma γ × α → β} (h : ∀ i, Measurable fun p : γ i × α => f (⟨i, p.1⟩, p.2)) :
    Measurable f := by
  intro t ht
  have e : f ⁻¹' t = ⋃ i, Prod.map (Sigma.mk i) id ''
      ((fun p : γ i × α => f (⟨i, p.1⟩, p.2)) ⁻¹' t) := by
    ext ⟨⟨i, x⟩, a⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hx
      exact ⟨i, (x, a), hx, rfl⟩
    · rintro ⟨j, ⟨y, b⟩, hy, hyx⟩
      rw [← hyx]
      exact hy
  rw [e]
  exact .iUnion fun i => ((measurableEmbedding_sigmaMk i).prodMap
    MeasurableEmbedding.id).measurableSet_image.2 (h i ht)

/-- Measurability on a product with a countable sigma type on the right. -/
theorem measurable_prod_sigma {ι α β : Type*} [Countable ι] {γ : ι → Type*}
    [∀ i, MeasurableSpace (γ i)] [MeasurableSpace α] [MeasurableSpace β]
    {f : α × Sigma γ → β} (h : ∀ i, Measurable fun p : α × γ i => f (p.1, ⟨i, p.2⟩)) :
    Measurable f := by
  have hs : Measurable fun p : Sigma γ × α => f (p.2, p.1) :=
    measurable_sigma_prod fun i => (h i).comp measurable_swap
  exact hs.comp measurable_swap

/-- Measurability on a product with a sum type on the left. -/
theorem measurable_sum_prod {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {f : (α ⊕ β) × γ → δ}
    (h₁ : Measurable fun p : α × γ => f (.inl p.1, p.2))
    (h₂ : Measurable fun p : β × γ => f (.inr p.1, p.2)) : Measurable f := by
  have e : f = Sum.elim (fun p : α × γ => f (.inl p.1, p.2))
      (fun p : β × γ => f (.inr p.1, p.2)) ∘ MeasurableEquiv.sumProdDistrib α β γ := by
    funext p
    rcases p with ⟨a | b, c⟩ <;> rfl
  rw [e]
  exact (h₁.sumElim h₂).comp (MeasurableEquiv.measurable _)

/-- A finite fold of measurable steps is measurable. -/
theorem measurable_foldl {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (step : ι → α → β → β) (h : ∀ i, Measurable fun p : α × β => step i p.1 p.2)
    (l : List ι) {f : α → β} (hf : Measurable f) :
    Measurable fun a => l.foldl (fun z i => step i a z) (f a) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih ((h i).comp (measurable_id.prodMk hf))

end SigmaModel.HistBalance
