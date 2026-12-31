module

public import SigmaModel.Defs.Hist.Match

/-!
# Words and collections of one step (for l.hist.local/agree across grids, P2:L2176–2180)

The inverse of a history changes only coordinates on the blocks of its labels, the members of a
collection are listed without repetition, and the retained words and collections are measurable.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryMatchedAgreement

section Members

variable {X Y B J : Type} [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B]
  [Fintype J] [LinearOrder J] {n : ℕ} {block : X → B} {obsBlock : Y → B}
  {rules : J → MoveRule X Y B block obsBlock n} {budget : ℕ}

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem mem_memberList (γ : Collection rules budget) (g : Hist.Word rules (budget := budget)) :
    g ∈ memberList γ ↔ ∃ j, γ j = Sum.inr g := by
  unfold memberList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j, -, h⟩
    exact ⟨j, Sum.getRight?_eq_some_iff.mp h⟩
  · rintro ⟨j, h⟩
    refine ⟨j, (Finset.mem_sort _).mpr ?_, by rw [h]; rfl⟩
    unfold members
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; rfl⟩

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem nodup_memberList {cap : ℕ} {γ : Collection rules budget}
    (h : Collection.Valid cap γ) : (memberList γ).Nodup := by
  unfold memberList
  refine List.Nodup.filterMap (fun j k g hj hk => ?_) (Finset.sort_nodup _ _)
  have h1 := h.1 j g (Sum.getRight?_eq_some_iff.mp hj)
  have h2 := h.1 k g (Sum.getRight?_eq_some_iff.mp hk)
  exact le_antisymm (h1.2.2 k h2.2.1) (h2.2.2 j h1.2.1)

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem eq_empty_of_forall_not_mem {γ : Collection rules budget}
    (h : ∀ g, g ∉ memberList γ) : γ = empty := by
  funext j
  match hj : γ j with
  | Sum.inl () => rfl
  | Sum.inr g => exact absurd ((mem_memberList γ g).mpr ⟨j, hj⟩) (h g)

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem pending_subset (g : Hist.Word rules (budget := budget)) (k : ℕ) :
    g.pending k ⊆ g.1.1 := by
  unfold Hist.Word.pending
  refine List.foldlRecOn (motive := fun A => A ⊆ g.1.1) _ _ (Finset.Subset.refl _)
    fun A hA a _ => ?_
  split
  · exact (Finset.erase_subset _ _).trans hA
  · exact Finset.union_subset hA Finset.inter_subset_right

omit [Fintype X] [Fintype Y] [Fintype B] in
theorem attempt_label {g : Hist.Word rules (budget := budget)} (hg : g.Valid)
    {a : Attempt rules} (ha : a ∈ g.attempts) : a.1 ∈ g.1.1 := by
  unfold Hist.Word.attempts at ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact pending_subset g _ (hg.2.1 i).1

end Members

section Locality

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] (d : StepData X Y (Site R R) J n)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
theorem symm_attempt_agree (hloc : ∀ j, (d.rules j).Local) (a : Attempt d.rules)
    (r : State X Y n) (z : X ⊕ Y) (hz : d.blockOf z ∉ (d.rules a.1).patch) :
    joinState ((attemptMap a).symm r) z = joinState r z := by
  obtain ⟨j, o⟩ := a
  cases o with
  | none => rfl
  | some mark =>
    have hm : d.blockOf z ∉ (d.rules j).moving := fun h => hz ((hloc j).1 h)
    set x := ((d.rules j).map mark).symm r with hx
    have hr : (d.rules j).map mark x = r := Equiv.apply_symm_apply _ _
    change joinState x z = joinState r z
    rw [← hr]
    cases z with
    | inl z => exact ((hloc j).2.1 x mark z hm).symm
    | inr z => exact ((hloc j).2.2.1 x mark z hm).symm

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem word_undo_agree (hloc : ∀ j, (d.rules j).Local) {g : d.Word} (hg : g.Valid)
    (r : State X Y n) (z : X ⊕ Y) (hz : d.blockOf z ∉ g.sites) :
    joinState (g.undo r) z = joinState r z := by
  unfold Hist.Word.undo
  refine List.foldlRecOn (motive := fun x => joinState x z = joinState r z) _ _ rfl
    fun x hx a ha => ?_
  refine (symm_attempt_agree d hloc a x z fun h => hz ?_).trans hx
  unfold Hist.Word.sites
  exact Finset.mem_biUnion.mpr ⟨a.1, attempt_label hg (List.mem_reverse.mp ha), h⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem collection_undo_agree (hloc : ∀ j, (d.rules j).Local) (γ : d.Collection)
    (hγ : ∀ g ∈ memberList γ, g.Valid) (r : State X Y n) (z : X ⊕ Y)
    (hz : ∀ g ∈ memberList γ, d.blockOf z ∉ g.sites) :
    joinState (Collection.undo γ r) z = joinState r z := by
  unfold Collection.undo
  refine List.foldlRecOn (motive := fun x => joinState x z = joinState r z) _ _ rfl
    fun x hx g hg => ?_
  exact (word_undo_agree d hloc (hγ g hg) x z (hz g hg)).trans hx

end Locality

end SigmaModel.HistoryMatchedAgreement
