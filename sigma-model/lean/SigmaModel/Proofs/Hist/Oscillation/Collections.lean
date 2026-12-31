module

public import SigmaModel.Defs.Hist.Deletion

/-!
# HistoryInverseOscillation: active collections
Insertion and deletion of compatible histories, P2:L2061–2070.
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryInverseOscillation

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  /-- The conditions for adding a history, in the order used by the deletion definitions. -/
abbrev insertionAllowed (d : StepData X Y (Site R R) J n) (E : Set d.Word)
    (r : State X Y n) (γ : d.Collection) (g : d.Word) : Prop :=
  d.active E r γ ∧ g.IsHistory d.cap ∧ g ∉ E ∧ 0 < d.localWeight g r ∧
    ∀ h ∈ memberList γ, g.compatible h

variable {d : StepData X Y (Site R R) J n} {E : Set d.Word} {r : State X Y n}
  {γ : d.Collection} {g h : d.Word} {j k : J}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem word_mem_iff_slot : g ∈ memberList γ ↔ ∃ j, γ j = Sum.inr g := by
  classical
  simp only [memberList, List.mem_filterMap, Finset.mem_sort]
  constructor
  · rintro ⟨j, -, hj⟩
    cases hj' : γ j
    · simp [hj'] at hj
    · simp_all only [Sum.getRight?_inr, Option.some.injEq]
      exact ⟨j, hj'⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by simp [members, hj], by simp [hj]⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem erase_slot_of_ne (hk : j ≠ k) : Collection.erase γ k j = γ j :=
  Function.update_of_ne hk _ _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem erase_slot_self : Collection.erase γ j j = Sum.inl () :=
  Function.update_self j _ _

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem erase_active (hγ : d.active E r γ) (j : J) :
    d.active E r (Collection.erase γ j) := by
  have source : ∀ k h, Collection.erase γ j k = Sum.inr h → γ k = Sum.inr h := by
    intro k h hk
    by_cases hkj : k = j
    · subst k
      rw [erase_slot_self] at hk
      cases hk
    · rwa [erase_slot_of_ne hkj] at hk
  refine ⟨hγ.1, ⟨fun k h hk => hγ.2.1.1 k h (source k h hk), ?_⟩, ?_⟩
  · intro k l h₁ h₂ hkl hk hl
    exact hγ.2.1.2 k l h₁ h₂ hkl (source k h₁ hk) (source l h₂ hl)
  · intro h hh
    obtain ⟨k, hk⟩ := word_mem_iff_slot.mp hh
    exact hγ.2.2 h (word_mem_iff_slot.mpr ⟨k, source k h hk⟩)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem insertion_allowed_after_erase (hg : insertionAllowed d E r γ g) (j : J) :
    insertionAllowed d E r (Collection.erase γ j) g := by
  refine ⟨erase_active hg.1 j, hg.2.1, hg.2.2.1, hg.2.2.2.1, ?_⟩
  intro h hh
  obtain ⟨k, hk⟩ := word_mem_iff_slot.mp hh
  by_cases hkj : k = j
  · subst k
    rw [erase_slot_self] at hk
    cases hk
  · rw [erase_slot_of_ne hkj] at hk
    exact hg.2.2.2.2 h (word_mem_iff_slot.mpr ⟨k, hk⟩)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem failures_subset_pending (g : d.Word) (hg : g.IsHistory d.cap) :
    g.1.failures ⊆ g.1.1 := by
  intro k hk
  rw [hg.2.2.1, Hist.neighbourhood, Finset.mem_biUnion]
  exact ⟨k, hk, by simp [neighbours]⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem insert_eq_update (H : g.1.failures.Nonempty) :
    Collection.insert γ g = Function.update γ (g.1.failures.min' H) (Sum.inr g) := by
  simp [Collection.insert, H]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem insert_slot_empty (hg : insertionAllowed d E r γ g) :
    γ (g.1.failures.min' hg.2.1.2.1.1) = Sum.inl () := by
  generalize hval : γ (g.1.failures.min' hg.2.1.2.1.1) = val
  rcases val with (_ | h)
  · congr
  · have hcompat := hg.2.2.2.2 h (word_mem_iff_slot.mpr ⟨_, hval⟩)
    have hh := hg.1.2.1.1 _ h hval
    exact (Finset.disjoint_left.mp hcompat
      (failures_subset_pending g hg.2.1 (Finset.min'_mem _ _))
      (failures_subset_pending h hh.1 hh.2.1)).elim

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem insert_word_mem (hg : insertionAllowed d E r γ g) :
    h ∈ memberList (Collection.insert γ g) ↔ h = g ∨ h ∈ memberList γ := by
  let j := g.1.failures.min' hg.2.1.2.1.1
  have hi : Collection.insert γ g = Function.update γ j (Sum.inr g) :=
    insert_eq_update hg.2.1.2.1.1
  simp only [word_mem_iff_slot, hi]
  constructor
  · rintro ⟨k, hk⟩
    by_cases hkj : k = j
    · subst k
      simp_all
    · exact Or.inr ⟨k, by simpa only [Function.update_of_ne hkj] using hk⟩
  · rintro (rfl | ⟨k, hk⟩)
    · exact ⟨j, Function.update_self j _ _⟩
    · have hkj : k ≠ j := by
        rintro rfl
        rw [insert_slot_empty hg] at hk
        cases hk
      exact ⟨k, (Function.update_of_ne hkj _ _).trans hk⟩

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem insert_active (hg : insertionAllowed d E r γ g) :
    d.active E r (Collection.insert γ g) := by
  let j := g.1.failures.min' hg.2.1.2.1.1
  have hi : Collection.insert γ g = Function.update γ j (Sum.inr g) :=
    insert_eq_update hg.2.1.2.1.1
  refine ⟨hg.1.1, ⟨?_, ?_⟩, ?_⟩
  · intro k h hk
    rw [hi] at hk
    by_cases hkj : k = j
    · subst k
      rw [Function.update_self, Sum.inr.injEq] at hk
      subst h
      exact ⟨hg.2.1, Finset.min'_mem _ _, fun _ => Finset.min'_le _ _⟩
    · rw [Function.update_of_ne hkj] at hk
      exact hg.1.2.1.1 k h hk
  · intro k l h₁ h₂ hkl hk hl
    rw [hi] at hk hl
    by_cases hkj : k = j
    · subst k
      rw [Function.update_self, Sum.inr.injEq] at hk
      rw [Function.update_of_ne (Ne.symm hkl)] at hl
      subst h₁
      exact hg.2.2.2.2 h₂ (word_mem_iff_slot.mpr ⟨l, hl⟩)
    by_cases hlj : l = j
    · subst l
      rw [Function.update_self, Sum.inr.injEq] at hl
      rw [Function.update_of_ne hkj] at hk
      subst h₂
      exact (hg.2.2.2.2 h₁ (word_mem_iff_slot.mpr ⟨k, hk⟩)).symm
    · rw [Function.update_of_ne hkj] at hk
      rw [Function.update_of_ne hlj] at hl
      exact hg.1.2.1.2 k l h₁ h₂ hkl hk hl
  · intro h hh
    rcases (insert_word_mem hg).mp hh with rfl | hh
    · exact ⟨hg.2.2.1, hg.2.2.2.1⟩
    · exact hg.1.2.2 h hh

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem insertion_allowed_after_insert (hg : insertionAllowed d E r γ g) :
    insertionAllowed d E r (Collection.insert γ g) h ↔
      insertionAllowed d E r γ h ∧ h.compatible g := by
  constructor
  · intro hh
    exact ⟨⟨hg.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, fun k hk =>
      hh.2.2.2.2 k ((insert_word_mem hg).mpr (Or.inr hk))⟩,
      hh.2.2.2.2 g ((insert_word_mem hg).mpr (Or.inl rfl))⟩
  · rintro ⟨hh, hc⟩
    refine ⟨insert_active hg, hh.2.1, hh.2.2.1, hh.2.2.2.1, ?_⟩
    intro k hk
    rcases (insert_word_mem hg).mp hk with rfl | hk
    · exact hc
    · exact hh.2.2.2.2 k hk

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem compatible_insert_comm (hg : insertionAllowed d E r γ g)
    (hh : insertionAllowed d E r (Collection.insert γ g) h) :
    Collection.insert (Collection.insert γ g) h =
      Collection.insert (Collection.insert γ h) g := by
  have hne : g.1.failures.min' hg.2.1.2.1.1 ≠ h.1.failures.min' hh.2.1.2.1.1 := by
    intro he
    have hk := failures_subset_pending g hg.2.1 (Finset.min'_mem _ hg.2.1.2.1.1)
    rw [he] at hk
    exact Finset.disjoint_left.mp (insertion_allowed_after_insert hg |>.mp hh).2
      (failures_subset_pending h hh.2.1 (Finset.min'_mem _ _)) hk
  simp only [insert_eq_update hg.2.1.2.1.1, insert_eq_update hh.2.1.2.1.1]
  exact Function.update_comm hne _ _ _

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem insert_members (hg : insertionAllowed d E r γ g) :
    members (Collection.insert γ g) = insert (g.1.failures.min' hg.2.1.2.1.1) (members γ) := by
  classical
  rw [insert_eq_update hg.2.1.2.1.1]
  ext k
  by_cases hk : k = g.1.failures.min' hg.2.1.2.1.1
  · subst k
    simp [members]
  · simp [members, hk]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem insert_slot_not_mem (hg : insertionAllowed d E r γ g) :
    g.1.failures.min' hg.2.1.2.1.1 ∉ members γ := by
  simp [members, insert_slot_empty hg]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem erase_insert_at_slot (hg : insertionAllowed d E r γ g) :
    Collection.erase (Collection.insert γ g) (g.1.failures.min' hg.2.1.2.1.1) = γ := by
  rw [insert_eq_update hg.2.1.2.1.1]
  simp only [Collection.erase, Function.update_idem]
  conv_lhs => rw [← insert_slot_empty hg]
  exact Function.update_eq_self _ _

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem erase_insert_of_mem (hg : insertionAllowed d E r γ g) (hj : j ∈ members γ) :
    Collection.erase (Collection.insert γ g) j = Collection.insert (Collection.erase γ j) g := by
  simp only [insert_eq_update hg.2.1.2.1.1, Collection.erase]
  have hne : g.1.failures.min' hg.2.1.2.1.1 ≠ j := by
    intro he
    exact insert_slot_not_mem hg (he.symm ▸ hj)
  exact Function.update_comm hne _ _ _

end SigmaModel.HistoryInverseOscillation


