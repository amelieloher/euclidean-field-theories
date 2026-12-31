module

public import SigmaModel.Statements.Hist.Inverse
public import SigmaModel.Statements.Hist.Rates
public import SigmaModel.Proofs.Hist.Oscillation.Collections

/-! # Insertions and deletions for HistoryInverseEnergy (P2:L2061–2070) -/

public section

namespace SigmaModel.HistoryInverseEnergy

open Hist Compact
open HistoryInverseOscillation (insertionAllowed)

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem mem_memberList_iff {γ : d.Collection} {g : d.Word} :
    g ∈ memberList γ ↔ ∃ j, γ j = Sum.inr g := by
  classical
  simp only [memberList, List.mem_filterMap, Finset.mem_sort]
  constructor
  · rintro ⟨j, _, hj⟩
    refine ⟨j, ?_⟩
    cases h : γ j <;> simp_all
  · rintro ⟨j, hj⟩
    exact ⟨j, by simp [members, hj], by simp [hj]⟩



omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem failure_mem_pending {g : d.Word} (hg : g.IsHistory d.cap)
    {j : J} (hj : j ∈ g.1.failures) : j ∈ g.1.1 := by
  classical
  rw [hg.2.2.1, Hist.neighbourhood, Finset.mem_biUnion]
  exact ⟨j, hj, by simp [neighbours]⟩

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem erase_admits {E : Set d.Word} {r : State X Y n} {γ : d.Collection}
    (ha : d.active E r γ) {j : J} {g : d.Word} (hj : γ j = Sum.inr g) :
    insertionAllowed d E r (Collection.erase γ j) g ∧
      Collection.insert (Collection.erase γ j) g = γ := by
  classical
  have aux : ∀ k h, Collection.erase γ j k = Sum.inr h → k ≠ j ∧ γ k = Sum.inr h := by
    intro k h hk
    by_cases he : k = j
    · simp [Collection.erase, he] at hk
    · exact ⟨he, by simpa [Collection.erase, Function.update_of_ne he] using hk⟩
  obtain ⟨hg, hmem, hmin⟩ := ha.2.1.1 j g hj
  have hfactor := ha.2.2 g (mem_memberList_iff.mpr ⟨j, hj⟩)
  refine ⟨⟨⟨ha.1, ⟨?_, ?_⟩, ?_⟩, hg, hfactor.1, hfactor.2, ?_⟩, ?_⟩
  · exact fun k h hk => ha.2.1.1 k h (aux k h hk).2
  · exact fun k l h f hkl hk hl => ha.2.1.2 k l h f hkl (aux k h hk).2 (aux l f hl).2
  · intro h hh
    obtain ⟨k, hk⟩ := mem_memberList_iff.mp hh
    exact ha.2.2 h (mem_memberList_iff.mpr ⟨k, (aux k h hk).2⟩)
  · intro h hh
    obtain ⟨k, hk⟩ := mem_memberList_iff.mp hh
    obtain ⟨hne, he⟩ := aux k h hk
    exact ha.2.1.2 j k g h hne.symm hj he
  · have he : g.1.failures.min' ⟨j, hmem⟩ = j :=
      le_antisymm (Finset.min'_le _ _ hmem) (hmin _ (Finset.min'_mem _ _))
    rw [Collection.insert, dite_eq_left (show g.1.failures.Nonempty from ⟨j, hmem⟩), he,
      Collection.erase, Function.update_idem, ← hj, Function.update_eq_self]


omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem insert_active {E : Set d.Word} {r : State X Y n} {γ : d.Collection} {g : d.Word}
    (ha : insertionAllowed d E r γ g) :
    ∃ j, γ j = Sum.inl () ∧ j ∈ g.1.failures ∧
      Collection.insert γ g = Function.update γ j (Sum.inr g) ∧
      d.active E r (Collection.insert γ g) := by
  classical
  let j := g.1.failures.min' ha.2.1.2.1.1
  have hj : j ∈ g.1.failures := Finset.min'_mem _ _
  have hf : Collection.insert γ g = Function.update γ j (Sum.inr g) := by
    rw [Collection.insert, dite_eq_left ha.2.1.2.1.1]
  have hcomp : ∀ k h, γ k = Sum.inr h → g.compatible h :=
    fun k h hk => ha.2.2.2.2 h (mem_memberList_iff.mpr ⟨k, hk⟩)
  have hj0 : γ j = Sum.inl () := by
    cases he : γ j with
    | inl a => cases a; rfl
    | inr h =>
      have hn := ha.1.2.1.1 _ _ he
      exact (Finset.disjoint_left.mp (hcomp j h he) (failure_mem_pending ha.2.1 hj)
        (failure_mem_pending hn.1 hn.2.1)).elim
  refine ⟨j, hj0, hj, hf, ?_⟩
  rw [hf]
  refine ⟨ha.1.1, ⟨?_, ?_⟩, ?_⟩
  · intro k h hk
    by_cases hkj : k = j
    · subst k
      simp at hk
      subst h
      exact ⟨ha.2.1, hj, fun i hi => Finset.min'_le _ _ hi⟩
    · exact ha.1.2.1.1 k h (by simpa [Function.update_of_ne hkj] using hk)
  · intro k l h f hkl hk hl
    by_cases hkj : k = j
    · subst k
      simp at hk
      subst h
      exact hcomp l f (by simpa [Function.update_of_ne hkl.symm] using hl)
    by_cases hlj : l = j
    · subst l
      simp at hl
      subst f
      exact (hcomp k h (by simpa [Function.update_of_ne hkj] using hk)).symm
    · exact ha.1.2.1.2 k l h f hkl (by simpa [Function.update_of_ne hkj] using hk)
        (by simpa [Function.update_of_ne hlj] using hl)
  · intro h hh
    obtain ⟨k, hk⟩ := mem_memberList_iff.mp hh
    by_cases hkj : k = j
    · subst k
      simp at hk
      subst h
      exact ⟨ha.2.2.1, ha.2.2.2.1⟩
    · exact ha.1.2.2 h (mem_memberList_iff.mpr
        ⟨k, by simpa [Function.update_of_ne hkj] using hk⟩)
omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem erase_insert_comm {E : Set d.Word} {r : State X Y n} {γ : d.Collection} {g : d.Word}
    (ha : insertionAllowed d E r γ g) {j : J} {h : d.Word} (hj : γ j = Sum.inr h) :
    insertionAllowed d E r (Collection.erase γ j) g ∧
      (Collection.insert γ g) j = Sum.inr h ∧
      Collection.erase (Collection.insert γ g) j = Collection.insert (Collection.erase γ j) g := by
  classical
  obtain ⟨k, hk0, hk, hins, _⟩ := insert_active ha
  have hne : j ≠ k := by
    rintro rfl
    rw [hj] at hk0
    cases hk0
  have ha' : insertionAllowed d E r (Collection.erase γ j) g := by
    refine ⟨(erase_admits ha.1 hj).1.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ?_⟩
    intro f hf
    obtain ⟨l, hl⟩ := mem_memberList_iff.mp hf
    have hlj : l ≠ j := by
      rintro rfl
      simp [Collection.erase] at hl
    exact ha.2.2.2.2 f (mem_memberList_iff.mpr
      ⟨l, by simpa [Collection.erase, Function.update_of_ne hlj] using hl⟩)
  have hkmin : g.1.failures.min' ⟨k, hk⟩ = k := by
    have heq : Collection.insert γ g =
        Function.update γ (g.1.failures.min' ⟨k, hk⟩) (Sum.inr g) := by
      rw [Collection.insert, dite_eq_left (show g.1.failures.Nonempty from ⟨k, hk⟩)]
    by_contra hne'
    have hval := congrFun (hins.symm.trans heq) k
    simp [Function.update_of_ne (Ne.symm hne'), hk0] at hval
  refine ⟨ha', by rw [hins, Function.update_of_ne hne, hj], ?_⟩
  rw [hins, Collection.insert, dite_eq_left (show g.1.failures.Nonempty from ⟨k, hk⟩), hkmin]
  exact Function.update_comm hne.symm _ _ _

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem insert_after_insert {E : Set d.Word} {r : State X Y n} {γ : d.Collection}
    {g h : d.Word} (hg : insertionAllowed d E r γ g)
    (hh : insertionAllowed d E r (Collection.insert γ g) h) :
    insertionAllowed d E r γ h ∧ insertionAllowed d E r (Collection.insert γ h) g ∧
      Collection.insert (Collection.insert γ g) h =
        Collection.insert (Collection.insert γ h) g := by
  classical
  obtain ⟨j, hj0, hj, hgj, _⟩ := insert_active hg
  have hcompat : h.compatible g := hh.2.2.2.2 g (mem_memberList_iff.mpr
    ⟨j, by rw [hgj, Function.update_self]⟩)
  have hh₀ : insertionAllowed d E r γ h := by
    refine ⟨hg.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, ?_⟩
    intro f hf
    obtain ⟨l, hl⟩ := mem_memberList_iff.mp hf
    have hlj : l ≠ j := by rintro rfl; rw [hj0] at hl; cases hl
    exact hh.2.2.2.2 f (mem_memberList_iff.mpr
      ⟨l, by rw [hgj, Function.update_of_ne hlj, hl]⟩)
  obtain ⟨k, hk0, hk, hhk, hha⟩ := insert_active hh₀
  have hne : j ≠ k := by
    rintro rfl
    exact Finset.disjoint_left.mp hcompat (failure_mem_pending hh.2.1 hk)
      (failure_mem_pending hg.2.1 hj)
  refine ⟨hh₀, ⟨hha, hg.2.1, hg.2.2.1, hg.2.2.2.1, ?_⟩, ?_⟩
  · intro f hf
    obtain ⟨l, hl⟩ := mem_memberList_iff.mp hf
    by_cases hlk : l = k
    · subst l
      rw [hhk, Function.update_self] at hl
      cases hl
      exact hcompat.symm
    · rw [hhk, Function.update_of_ne hlk] at hl
      exact hg.2.2.2.2 f (mem_memberList_iff.mpr ⟨l, hl⟩)
  · have hmin (f : d.Word) (a : J) (hf : f.1.failures.Nonempty)
        (he : Collection.insert γ f = Function.update γ a (Sum.inr f))
        (ha : γ a = Sum.inl ()) : f.1.failures.min' hf = a := by
      by_contra hne'
      rw [Collection.insert, dite_eq_left hf] at he
      have hval := congrFun he a
      simp [Function.update_of_ne (Ne.symm hne'), ha] at hval
    rw [Collection.insert, dite_eq_left hh.2.1.2.1.1,
      hmin h k _ hhk hk0, hgj]
    conv_rhs => rw [Collection.insert, dite_eq_left hg.2.1.2.1.1, hmin g j _ hgj hj0, hhk]
    exact Function.update_comm hne _ _ _

end SigmaModel.HistoryInverseEnergy
