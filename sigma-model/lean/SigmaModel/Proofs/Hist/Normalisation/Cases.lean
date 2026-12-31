module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Measurability over sum, sigma and finite case types

General lemmas for HistoryNormalisation (P2:L1789–1798, L1876–1878): words are a
sigma type over finitely many shapes, collections are products of sum types.
-/

public section

open MeasureTheory

namespace SigmaModel.HistoryNormalisation

theorem measurableEmbedding_sigmaMk {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (i : ι) : MeasurableEmbedding (Sigma.mk i : β i → Sigma β) where
  injective := sigma_mk_injective
  measurable := fun _ ht => (MeasurableSpace.measurableSet_iInf.1 ht) i
  measurableSet_image' := fun s hs => by
    refine MeasurableSpace.measurableSet_iInf.2 fun a => ?_
    change MeasurableSet (Sigma.mk a ⁻¹' (Sigma.mk i '' s))
    by_cases h : a = i
    · subst h
      rwa [Set.preimage_image_eq s sigma_mk_injective]
    · have : Sigma.mk a ⁻¹' (Sigma.mk i '' s) = (∅ : Set (β a)) := by
        refine Set.eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨y, _, hy⟩ := hx
        exact h (congrArg Sigma.fst hy).symm
      rw [this]
      exact MeasurableSet.empty

/-- A function on a countable sigma type times a space is measurable fibre by fibre. -/
theorem measurable_sigma_prod {ι α γ : Type*} [Countable ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] [MeasurableSpace α] [MeasurableSpace γ]
    {f : Sigma β × α → γ} (hf : ∀ i, Measurable fun p : β i × α => f (⟨i, p.1⟩, p.2)) :
    Measurable f := by
  intro t ht
  have h : f ⁻¹' t = ⋃ i, Prod.map (Sigma.mk i) id ''
      ((fun p : β i × α => f (⟨i, p.1⟩, p.2)) ⁻¹' t) := by
    ext ⟨⟨i, b⟩, a⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · exact fun h => ⟨i, (b, a), h, rfl⟩
    · rintro ⟨j, q, hq, e⟩
      rw [← e]
      exact hq
  rw [h]
  exact MeasurableSet.iUnion fun i =>
    ((measurableEmbedding_sigmaMk i).prodMap MeasurableEmbedding.id).measurableSet_image' (hf i ht)

theorem measurable_sum_prod {β β' α γ : Type*} [MeasurableSpace β] [MeasurableSpace β']
    [MeasurableSpace α] [MeasurableSpace γ] {f : (β ⊕ β') × α → γ}
    (hl : Measurable fun p : β × α => f (Sum.inl p.1, p.2))
    (hr : Measurable fun p : β' × α => f (Sum.inr p.1, p.2)) : Measurable f := by
  have h : f = Sum.elim (fun p : β × α => f (Sum.inl p.1, p.2))
      (fun p : β' × α => f (Sum.inr p.1, p.2)) ∘ MeasurableEquiv.sumProdDistrib β β' α := by
    funext ⟨b, a⟩
    cases b <;> rfl
  rw [h]
  exact (hl.sumElim hr).comp (MeasurableEquiv.sumProdDistrib β β' α).measurable

theorem measurable_of_cases {ι α γ : Type*} [Countable ι] [MeasurableSpace α]
    [MeasurableSpace γ] (s : α → ι) (hs : ∀ i, MeasurableSet {x | s x = i})
    {f : ι → α → γ} (hf : ∀ i, Measurable (f i)) : Measurable fun x => f (s x) x := by
  intro t ht
  have h : (fun x => f (s x) x) ⁻¹' t = ⋃ i, {x | s x = i} ∩ f i ⁻¹' t := by
    ext x
    simp
  rw [h]
  exact MeasurableSet.iUnion fun i => (hs i).inter (hf i ht)

theorem measurableSet_of_cases {ι α : Type*} [Countable ι] [MeasurableSpace α]
    (s : α → ι) (hs : ∀ i, MeasurableSet {x | s x = i})
    {p : ι → α → Prop} (hp : ∀ i, MeasurableSet {x | p i x}) :
    MeasurableSet {x | p (s x) x} := by
  have h : {x | p (s x) x} = ⋃ i, {x | s x = i} ∩ {x | p i x} := by
    ext x
    simp
  rw [h]
  exact MeasurableSet.iUnion fun i => (hs i).inter (hp i)

theorem measurable_foldl {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {F : ι → α × β → β} (hF : ∀ i, Measurable (F i)) (l : List ι) {g : α → β}
    (hg : Measurable g) : Measurable fun a => l.foldl (fun z i => F i (a, z)) (g a) := by
  induction l generalizing g with
  | nil => exact hg
  | cons i l ih => exact ih ((hF i).comp (measurable_id.prodMk hg))

theorem measurable_foldr {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {F : ι → α × β → β} (hF : ∀ i, Measurable (F i)) (l : List ι) {g : α → β}
    (hg : Measurable g) : Measurable fun a => l.foldr (fun i z => F i (a, z)) (g a) := by
  induction l with
  | nil => exact hg
  | cons i l ih => exact (hF i).comp (measurable_id.prodMk ih)

end SigmaModel.HistoryNormalisation
