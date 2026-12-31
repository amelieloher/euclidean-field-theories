module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Measurability on disjoint unions, sums and folds

General facts, used for the history words of `HistoryBirthRates` and `HistoryWordSum`
(P2:L1982–1987, L2037).
-/

public section

open MeasureTheory

namespace SigmaModel.HistoryBirthRates

theorem measurableSet_of_sigma {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {s : Set (Sigma β)} (h : ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s)) : MeasurableSet s :=
  MeasurableSpace.measurableSet_iInf.mpr h

theorem measurable_sigma_mk {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)] (i : ι) :
    Measurable (Sigma.mk i : β i → Sigma β) :=
  Measurable.of_le_map (iInf_le (fun j => MeasurableSpace.map (Sigma.mk j) _) i)

/-- A function on a product with a countable disjoint union is measurable if it is so on
every summand. -/
theorem measurable_prod_sigma {α γ ι : Type*} {β : ι → Type*} [MeasurableSpace α]
    [MeasurableSpace γ] [Countable ι] [∀ i, MeasurableSpace (β i)] {f : α × Sigma β → γ}
    (h : ∀ i, Measurable fun p : α × β i => f (p.1, ⟨i, p.2⟩)) : Measurable f := by
  have hemb : ∀ i, MeasurableEmbedding (Sigma.mk i : β i → Sigma β) := by
    intro i
    refine ⟨sigma_mk_injective, measurable_sigma_mk i, fun {s} hs => ?_⟩
    refine measurableSet_of_sigma fun j => ?_
    by_cases hj : j = i
    · subst hj
      rwa [Set.preimage_image_eq _ sigma_mk_injective]
    · have : Sigma.mk j ⁻¹' (Sigma.mk i '' s) = (∅ : Set (β j)) := by
        refine Set.eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨y, -, hy⟩ := hx
        exact hj (congrArg Sigma.fst hy).symm
      rw [this]
      exact MeasurableSet.empty
  intro t ht
  have he : f ⁻¹' t = ⋃ i, Prod.map id (Sigma.mk i) ''
      ((fun p : α × β i => f (p.1, ⟨i, p.2⟩)) ⁻¹' t) := by
    ext ⟨a, i, b⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hf
      exact ⟨i, (a, b), hf, rfl⟩
    · rintro ⟨j, p, hf, hp⟩
      rw [← hp]
      exact hf
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    (MeasurableEmbedding.id.prodMap (hemb i)).measurableSet_image.mpr (h i ht)

theorem measurable_list_foldl {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (l : List ι) (F : ι → α → β → β) (hF : ∀ i, Measurable fun p : α × β => F i p.1 p.2)
    (g : α → β) (hg : Measurable g) :
    Measurable fun a => l.foldl (fun b i => F i a b) (g a) := by
  induction l generalizing g with
  | nil => simpa using hg
  | cons i l ih => exact ih _ ((hF i).comp (measurable_id.prodMk hg))

theorem measurable_prod_sum {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {f : α → β → δ} {g : α → γ → δ}
    (hf : Measurable fun p : α × β => f p.1 p.2) (hg : Measurable fun p : α × γ => g p.1 p.2) :
    Measurable fun p : α × (β ⊕ γ) => Sum.elim (f p.1) (g p.1) p.2 := by
  have h := (hf.sumElim hg).comp (MeasurableEquiv.prodSumDistrib α β γ).measurable
  convert h using 1
  funext ⟨a, b⟩
  cases b <;> rfl

end SigmaModel.HistoryBirthRates
