module

public import SigmaModel.Proofs.Hist.InverseExists.Collections
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# HistoryInverseExists: measurability on the space of collections
P2:L2087. Removal, addition and the addition condition read only the finitely
many shapes of the histories. The reference measure of histories is finite.
-/

public section

open MeasureTheory SigmaModel.Compact
open scoped ENNReal

namespace SigmaModel.HistoryInverseExists

open Hist

variable {X Y B J : Type} [Fintype B] [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}
  {block : X → B} {obsBlock : Y → B} {rules : J → MoveRule X Y B block obsBlock n}
  {budget : ℕ}

/-- The shape of the history in a slot, if there is one. -/
@[expose] def slotShape (s : Unit ⊕ Word rules (budget := budget)) : Option (Shape J budget) :=
  Sum.elim (fun _ => none) (fun g => some g.1) s

omit [Fintype B] [Fintype J] [LinearOrder J] in
/-- Every condition on the shape of a history is measurable. -/
lemma measurableSet_shape (p : Shape J budget → Prop) :
    MeasurableSet {g : Word rules (budget := budget) | p g.1} := by
  refine MeasurableSpace.measurableSet_iInf.2 fun s => ?_
  change MeasurableSet (Sigma.mk s ⁻¹' {g : Word rules (budget := budget) | p g.1})
  by_cases h : p s
  · convert MeasurableSet.univ
    exact Set.eq_univ_of_forall fun _ => h
  · convert MeasurableSet.empty
    exact Set.eq_empty_of_forall_notMem fun _ => h

omit [Fintype B] [Fintype J] [LinearOrder J] in
lemma measurableSet_slotShape (a : Option (Shape J budget)) :
    MeasurableSet {s : Unit ⊕ Word rules (budget := budget) | slotShape s = a} := by
  refine measurableSet_sum_iff.2 ⟨?_, ?_⟩
  · change MeasurableSet {_u : Unit | (none : Option (Shape J budget)) = a}
    exact MeasurableSet.const _
  · exact measurableSet_shape fun t => some t = a

omit [Fintype B] [LinearOrder J] in
/-- A condition on the shapes of a collection and of a history is measurable. -/
lemma measurableSet_shapes
    (p : (J → Option (Shape J budget)) → Shape J budget → Prop) :
    MeasurableSet {z : Collection rules budget × Word rules (budget := budget) |
      p (fun j => slotShape (z.1 j)) z.2.1} := by
  have key : {z : Collection rules budget × Word rules (budget := budget) |
        p (fun j => slotShape (z.1 j)) z.2.1} =
      ⋃ q ∈ {q : (J → Option (Shape J budget)) × Shape J budget | p q.1 q.2},
        (⋂ j, {γ : Collection rules budget | slotShape (γ j) = q.1 j}) ×ˢ
          {g : Word rules (budget := budget) | g.1 = q.2} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_iInter,
      exists_prop]
    constructor
    · intro h
      exact ⟨(fun j => slotShape (z.1 j), z.2.1), h, fun _ => rfl, rfl⟩
    · rintro ⟨⟨a, s⟩, h, ha, hs⟩
      have : (fun j => slotShape (z.1 j)) = a := funext ha
      rw [this, hs]
      exact h
  rw [key]
  refine MeasurableSet.biUnion (Set.to_countable _) fun q _ => ?_
  refine MeasurableSet.prod (MeasurableSet.iInter fun j => ?_)
    (measurableSet_shape fun s => s = q.2)
  exact measurable_pi_apply (X := fun _ : J => Unit ⊕ Word rules (budget := budget)) j
    (measurableSet_slotShape (q.1 j))

omit [Fintype B] [LinearOrder J] in
lemma measurableSet_mem_members (j : J) :
    MeasurableSet {γ : Collection rules budget | j ∈ members γ} := by
  have h : {γ : Collection rules budget | j ∈ members γ} =
      (fun γ : Collection rules budget => γ j) ⁻¹' Set.range Sum.inr := by
    ext γ
    simp only [Set.mem_ofPred_eq, mem_members, Set.mem_preimage, Set.mem_range]
    cases γ j <;> simp
  rw [h]
  exact measurable_pi_apply (X := fun _ : J => Unit ⊕ Word rules (budget := budget)) j
    measurableSet_range_inr

omit [Fintype B] [Fintype J] in
lemma measurable_collection_erase (j : J) :
    Measurable (fun γ : Collection rules budget => Collection.erase γ j) := by
  refine Measurable.of_eval fun k => ?_
  by_cases h : k = j
  · subst h
    simp only [Collection.erase, Function.update_self]
    exact measurable_const
  · simp only [Collection.erase, Function.update_of_ne h]
    exact measurable_pi_apply k

omit [Fintype B] [Fintype J] in
lemma measurable_collection_insert :
    Measurable (fun z : Collection rules budget × Word rules (budget := budget) =>
      Collection.insert z.1 z.2) := by
  classical
  refine Measurable.of_eval fun k => ?_
  let p : Shape J budget → Prop := fun s => ∃ H : s.failures.Nonempty, s.failures.min' H = k
  have h : (fun z : Collection rules budget × Word rules (budget := budget) =>
      Collection.insert z.1 z.2 k) =
      fun z => if p z.2.1 then Sum.inr z.2 else z.1 k := by
    funext z
    by_cases H : z.2.1.failures.Nonempty
    · rw [insert_eq H]
      by_cases hk : z.2.1.failures.min' H = k
      · have hp : p z.2.1 := ⟨H, hk⟩
        rw [ite_eq_left hp, ← hk, Function.update_self]
      · have hp : ¬p z.2.1 := fun ⟨_, e⟩ => hk e
        rw [ite_eq_right hp, Function.update_of_ne (Ne.symm hk)]
    · have hp : ¬p z.2.1 := fun ⟨e, _⟩ => H e
      rw [ite_eq_right hp]
      unfold Collection.insert
      rw [dite_eq_right H]
  rw [h]
  refine Measurable.ite ?_ (measurable_inr.comp measurable_snd)
    ((measurable_pi_apply k).comp measurable_fst)
  exact measurable_snd (measurableSet_shape p)

omit [Fintype B] [Fintype J] in
/-- Composition form. It spares the elaborator from unfolding the insertion. -/
lemma measurable_insert_comp {α : Type*} [MeasurableSpace α]
    {f : α → Collection rules budget} {g : α → Word rules (budget := budget)}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => Collection.insert (f a) (g a)) :=
  Measurable.comp
    (g := fun z : Collection rules budget × Word rules (budget := budget) =>
      Collection.insert z.1 z.2)
    (f := fun a => (f a, g a)) measurable_collection_insert (hf.prodMk hg)

instance finite_priorityReference : IsFiniteMeasure priorityReference :=
  ⟨by simp [priorityReference]⟩

omit [Fintype B] [LinearOrder J] in
/-- The reference measure on all words has finite mass. -/
lemma finite_wordReference (h : ∀ j, IsProbabilityMeasure (rules j).reference) :
    IsFiniteMeasure (wordReference (rules := rules) (budget := budget)) := by
  have mark : ∀ (s : Shape J budget) (i : Fin s.2.1.val),
      IsFiniteMeasure (markReference (rules := rules) s i) := by
    intro s i
    unfold markReference
    split_ifs
    · have := h (s.2.2 i).1
      infer_instance
    · infer_instance
  unfold wordReference
  rw [Measure.sum_fintype]
  refine ⟨?_⟩
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine ENNReal.sum_lt_top.2 fun s _ => ?_
  have := mark s
  exact measure_lt_top _ _

omit [Fintype B] in
lemma finite_historyReference (h : ∀ j, IsProbabilityMeasure (rules j).reference) (cap : ℕ) :
    IsFiniteMeasure (historyReference (rules := rules) (budget := budget) cap) := by
  have := finite_wordReference (budget := budget) h
  unfold historyReference
  infer_instance

end SigmaModel.HistoryInverseExists
