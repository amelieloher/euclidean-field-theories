module

public import SigmaModel.Defs.Hist.Deletion

/-!
# HistoryInverseExists: addition and removal of histories
P2:L1787–1800, L1982–2001. Combinatorics of the slots of a collection, the
active states and the ratio of weights which gives the birth rate.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.HistoryInverseExists

open Hist

section Slots

variable {X Y B J : Type} [Fintype B] [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}
  {block : X → B} {obsBlock : Y → B} {rules : J → MoveRule X Y B block obsBlock n}
  {budget cap : ℕ} {γ : Collection rules budget} {g : Word rules (budget := budget)}

omit [Fintype B] in
lemma mem_memberList : g ∈ memberList γ ↔ ∃ j, γ j = Sum.inr g := by
  simp only [memberList, List.mem_filterMap, Finset.mem_sort, members, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, -, hj⟩
    exact ⟨j, Sum.getRight?_eq_some_iff.mp hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by simp [hj], by simp [hj]⟩

omit [Fintype B] [LinearOrder J] in
lemma mem_members {j : J} : j ∈ members γ ↔ (γ j).isRight := by
  simp [members]

omit [Fintype B] [LinearOrder J] in
lemma notMem_members {j : J} : j ∉ members γ ↔ γ j = Sum.inl () := by
  rw [mem_members]
  cases γ j <;> simp

omit [Fintype B] in
/-- The product over the members, read slot by slot. -/
lemma prod_memberList (f : Word rules (budget := budget) → ℝ) (γ : Collection rules budget) :
    ((memberList γ).map f).prod = ∏ j, Sum.elim (fun _ => (1 : ℝ)) f (γ j) := by
  have key : ∀ l : List J,
      ((l.filterMap fun j => (γ j).getRight?).map f).prod =
        (l.map fun j => Sum.elim (fun _ => (1 : ℝ)) f (γ j)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rcases ha : γ a with u | w
      · simp [ha, ih]
      · simp [ha, ih]
  unfold memberList
  rw [key, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
  rw [notMem_members.mp hj]
  rfl

omit [Fintype B] in
lemma failures_nonempty (hg : g.IsHistory cap) : g.1.failures.Nonempty :=
  hg.2.1.1

omit [Fintype B] in
lemma failures_subset (hg : g.IsHistory cap) : g.1.failures ⊆ g.1.1 := by
  intro j hj
  rw [hg.2.2.1]
  simp only [Hist.neighbourhood, Finset.mem_biUnion]
  exact ⟨j, hj, by simp [neighbours]⟩

omit [Fintype B] in
/-- A history occupies at least one block. -/
lemma sites_nonempty (hg : g.IsHistory cap)
    (hloc : ∀ j, (rules j).Local) (hmov : ∀ j, (rules j).moving.Nonempty) :
    g.sites.Nonempty := by
  obtain ⟨j, hj⟩ := failures_nonempty hg
  obtain ⟨x, hx⟩ := hmov j
  refine ⟨x, ?_⟩
  simp only [Word.sites, Finset.mem_biUnion]
  exact ⟨j, failures_subset hg hj, (hloc j).1 hx⟩

omit [Fintype B] [Fintype J] in
/-- The slot occupied by a history. -/
lemma insert_eq (H : g.1.failures.Nonempty) :
    Collection.insert γ g = Function.update γ (g.1.failures.min' H) (Sum.inr g) := by
  unfold Collection.insert
  exact dite_eq_left H

omit [Fintype B] in
lemma slot_free (hγ : Collection.Valid cap γ) (hg : g.IsHistory cap)
    (hc : ∀ k ∈ memberList γ, g.compatible k) (H : g.1.failures.Nonempty) :
    γ (g.1.failures.min' H) = Sum.inl () := by
  rcases hs : γ (g.1.failures.min' H) with u | w
  · rfl
  · have hw := (hγ.1 _ _ hs).2.1
    have hd := hc w (mem_memberList.mpr ⟨_, hs⟩)
    have h1 := failures_subset (hγ.1 _ _ hs).1 hw
    have h2 := failures_subset hg (g.1.failures.min'_mem H)
    exact absurd h1 (Finset.disjoint_left.mp hd h2)

omit [Fintype B] [Fintype J] in
/-- Removal of slot `j` keeps only older members. -/
lemma erase_some {j k : J} (hk : Collection.erase γ j k = Sum.inr g) :
    k ≠ j ∧ γ k = Sum.inr g := by
  by_cases hkj : k = j
  · subst hkj
    simp [Collection.erase] at hk
  · exact ⟨hkj, by simpa [Collection.erase, Function.update_of_ne hkj] using hk⟩

omit [Fintype B] in
lemma members_insert (H : g.1.failures.Nonempty) :
    members (Collection.insert γ g) =
      Insert.insert (g.1.failures.min' H) (members γ) := by
  ext k
  rw [Finset.mem_insert, mem_members, mem_members, insert_eq H]
  by_cases hk : k = g.1.failures.min' H
  · subst hk
    simp
  · simp [hk]

end Slots

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {E : Set d.Word} {r : State X Y n}
  {γ : d.Collection} {g h : d.Word}

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma weight_of_not (h : ¬d.active E r γ) : d.weight E r γ = 0 := by
  classical
  unfold StepData.weight
  exact ite_eq_right h

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma weight_of_active (h : d.active E r γ) :
    d.weight E r γ = Real.exp (d.exponent r γ) *
      ((memberList γ).map fun g => d.localWeight g r).prod := by
  classical
  unfold StepData.weight
  exact ite_eq_left h

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma weight_pos_iff : 0 < d.weight E r γ ↔ d.active E r γ := by
  by_cases h : d.active E r γ
  · rw [weight_of_active h]
    refine ⟨fun _ => h, fun _ => mul_pos (Real.exp_pos _) (List.prod_pos fun x hx => ?_)⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact (h.2.2 k hk).2
  · simp [weight_of_not h, h]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma active_empty (hr : r ∈ d.chart) : d.active E r empty := by
  refine ⟨hr, ⟨?_, ?_⟩, ?_⟩
  · intro j g hj
    simp [empty] at hj
  · intro j k g h _ hj
    simp [empty] at hj
  · intro g hg
    obtain ⟨j, hj⟩ := mem_memberList.mp hg
    simp [empty] at hj

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma active_erase (ha : d.active E r γ) (j : J) : d.active E r (Collection.erase γ j) := by
  refine ⟨ha.1, ⟨?_, ?_⟩, ?_⟩
  · intro k g hk
    exact ha.2.1.1 k g (erase_some hk).2
  · intro k l g h hkl hk hl
    exact ha.2.1.2 k l g h hkl (erase_some hk).2 (erase_some hl).2
  · intro g hg
    obtain ⟨k, hk⟩ := mem_memberList.mp hg
    exact ha.2.2 g (mem_memberList.mpr ⟨k, (erase_some hk).2⟩)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- A compatible history which keeps positive weight gives an active state. -/
lemma active_insert (ha : d.active E r γ) (hg : g.IsHistory d.cap) (hE : g ∉ E)
    (hw : 0 < d.localWeight g r) (hc : ∀ k ∈ memberList γ, g.compatible k) :
    d.active E r (Collection.insert γ g) := by
  have H := failures_nonempty hg
  have some_iff : ∀ k w, Collection.insert γ g k = Sum.inr w →
      (k = g.1.failures.min' H ∧ w = g) ∨ (k ≠ g.1.failures.min' H ∧ γ k = Sum.inr w) := by
    intro k w hk
    rw [insert_eq H] at hk
    by_cases he : k = g.1.failures.min' H
    · subst he
      rw [Function.update_self] at hk
      exact Or.inl ⟨rfl, (Sum.inr.inj hk).symm⟩
    · rw [Function.update_of_ne he] at hk
      exact Or.inr ⟨he, hk⟩
  refine ⟨ha.1, ⟨?_, ?_⟩, ?_⟩
  · intro k w hk
    rcases some_iff k w hk with ⟨rfl, rfl⟩ | ⟨-, h'⟩
    · exact ⟨hg, Finset.min'_mem _ _, fun l hl => Finset.min'_le _ _ hl⟩
    · exact ha.2.1.1 k w h'
  · intro k l v w hkl hk hl
    rcases some_iff k v hk with ⟨hk1, hv⟩ | ⟨-, hk'⟩ <;>
      rcases some_iff l w hl with ⟨hl1, hw'⟩ | ⟨-, hl'⟩
    · exact absurd (hk1.trans hl1.symm) hkl
    · rw [hv]
      exact hc w (mem_memberList.mpr ⟨l, hl'⟩)
    · rw [hw']
      exact (hc v (mem_memberList.mpr ⟨k, hk'⟩)).symm
    · exact ha.2.1.2 k l v w hkl hk' hl'
  · intro w hw'
    obtain ⟨k, hk⟩ := mem_memberList.mp hw'
    rcases some_iff k w hk with ⟨-, rfl⟩ | ⟨-, h'⟩
    · exact ⟨hE, hw⟩
    · exact ha.2.2 w (mem_memberList.mpr ⟨k, h'⟩)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma active_of_admits (h : d.admits E r γ g) : d.active E r (Collection.insert γ g) :=
  active_insert h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- A member of an active state can be added back to the state without it. -/
lemma admits_erase (ha : d.active E r γ) {j : J} (hj : γ j = Sum.inr g) :
    d.admits E r (Collection.erase γ j) g ∧
      Collection.insert (Collection.erase γ j) g = γ := by
  have hg := (ha.2.1.1 j g hj).1
  have H := failures_nonempty hg
  have hmin : g.1.failures.min' H = j :=
    le_antisymm (Finset.min'_le _ _ (ha.2.1.1 j g hj).2.1)
      (Finset.le_min' _ _ _ (ha.2.1.1 j g hj).2.2)
  have hm := ha.2.2 g (mem_memberList.mpr ⟨j, hj⟩)
  refine ⟨⟨active_erase ha j, hg, hm.1, hm.2, fun k hk => ?_⟩, ?_⟩
  · obtain ⟨l, hl⟩ := mem_memberList.mp hk
    exact ha.2.1.2 j l g k (erase_some hl).1.symm hj (erase_some hl).2
  · rw [insert_eq H, hmin, Collection.erase, Function.update_idem, ← hj,
      Function.update_eq_self]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma slot_notMem (h : d.admits E r γ g) (H : g.1.failures.Nonempty) :
    g.1.failures.min' H ∉ members γ :=
  notMem_members.mpr (slot_free h.1.2.1 h.2.1 h.2.2.2.2 H)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Removal of another member commutes with the addition. -/
lemma erase_insert (h : d.admits E r γ g) {j : J} (hj : j ∈ members γ) :
    d.admits E r (Collection.erase γ j) g ∧
      Collection.erase (Collection.insert γ g) j =
        Collection.insert (Collection.erase γ j) g := by
  have H := failures_nonempty h.2.1
  have hne : j ≠ g.1.failures.min' H := fun e => slot_notMem h H (e ▸ hj)
  refine ⟨⟨active_erase h.1 j, h.2.1, h.2.2.1, h.2.2.2.1, fun k hk => ?_⟩, ?_⟩
  · obtain ⟨l, hl⟩ := mem_memberList.mp hk
    exact h.2.2.2.2 k (mem_memberList.mpr ⟨l, (erase_some hl).2⟩)
  · rw [insert_eq H, insert_eq H]
    exact Function.update_comm hne.symm _ _ _

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Removing the added history gives the old state. -/
lemma erase_insert_self (h : d.admits E r γ g) (H : g.1.failures.Nonempty) :
    Collection.erase (Collection.insert γ g) (g.1.failures.min' H) = γ := by
  rw [insert_eq H, Collection.erase, Function.update_idem,
    ← slot_free h.1.2.1 h.2.1 h.2.2.2.2 H, Function.update_eq_self]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- An addition available after `g` is available before it, and the two commute. -/
lemma admits_comm (hg : d.admits E r γ g) (hh : d.admits E r (Collection.insert γ g) h) :
    d.admits E r γ h ∧ d.admits E r (Collection.insert γ h) g ∧
      Collection.insert (Collection.insert γ g) h =
        Collection.insert (Collection.insert γ h) g := by
  have Hg := failures_nonempty hg.2.1
  have Hh := failures_nonempty hh.2.1
  have old : ∀ k ∈ memberList γ, k ∈ memberList (Collection.insert γ g) := by
    intro k hk
    obtain ⟨l, hl⟩ := mem_memberList.mp hk
    refine mem_memberList.mpr ⟨l, ?_⟩
    have hne : l ≠ g.1.failures.min' Hg := by
      intro e
      rw [e, slot_free hg.1.2.1 hg.2.1 hg.2.2.2.2 Hg] at hl
      simp at hl
    rw [insert_eq Hg, Function.update_of_ne hne]
    exact hl
  have hgm : g ∈ memberList (Collection.insert γ g) :=
    mem_memberList.mpr ⟨g.1.failures.min' Hg, by rw [insert_eq Hg, Function.update_self]⟩
  have hhg : h.compatible g := hh.2.2.2.2 g hgm
  have h1 : d.admits E r γ h :=
    ⟨hg.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, fun k hk => hh.2.2.2.2 k (old k hk)⟩
  refine ⟨h1, ⟨active_of_admits h1, hg.2.1, hg.2.2.1, hg.2.2.2.1, fun k hk => ?_⟩, ?_⟩
  · obtain ⟨l, hl⟩ := mem_memberList.mp hk
    rw [insert_eq Hh] at hl
    by_cases he : l = h.1.failures.min' Hh
    · subst he
      rw [Function.update_self] at hl
      rw [← Sum.inr.inj hl]
      exact hhg.symm
    · rw [Function.update_of_ne he] at hl
      exact hg.2.2.2.2 k (mem_memberList.mpr ⟨l, hl⟩)
  · have hne : g.1.failures.min' Hg ≠ h.1.failures.min' Hh := by
      intro e
      have h1' := failures_subset hg.2.1 (g.1.failures.min'_mem Hg)
      have h2' := failures_subset hh.2.1 (h.1.failures.min'_mem Hh)
      rw [← e] at h2'
      exact Finset.disjoint_left.mp hhg h2' h1'
    rw [insert_eq Hh, insert_eq Hg, insert_eq Hg, insert_eq Hh]
    exact Function.update_comm hne _ _ _

/-- The compatibility condition of the birth rate, read on the slots. -/
@[expose] def Addable (g : d.Word) (γ : d.Collection) : Prop :=
  g.1.failures.Nonempty ∧ ∀ j k, γ j = Sum.inr k → g.compatible k

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The birth rate as a ratio of weights. This form is jointly measurable. -/
lemma rate_eq [Decidable (Addable g γ)] :
    d.rate E r γ g =
      if Addable g γ then d.weight E r (Collection.insert γ g) / d.weight E r γ else 0 := by
  classical
  unfold StepData.rate
  by_cases had : d.admits E r γ g
  · rw [ite_eq_left had]
    have H := failures_nonempty had.2.1
    have hA : Addable g γ :=
      ⟨H, fun j k hk => had.2.2.2.2 k (mem_memberList.mpr ⟨j, hk⟩)⟩
    have hprod : ((memberList (Collection.insert γ g)).map fun g => d.localWeight g r).prod =
        d.localWeight g r * ((memberList γ).map fun g => d.localWeight g r).prod := by
      rw [prod_memberList, prod_memberList]
      have hfree := slot_free had.1.2.1 had.2.1 had.2.2.2.2 H
      rw [Fintype.prod_eq_mul_prod_compl (g.1.failures.min' H),
        Fintype.prod_eq_mul_prod_compl (g.1.failures.min' H), insert_eq H,
        Function.update_self, hfree]
      simp only [Sum.elim_inr, Sum.elim_inl, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (by simpa using hk)]
    have hpos : 0 < ((memberList γ).map fun g => d.localWeight g r).prod := by
      refine List.prod_pos fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact (had.1.2.2 k hk).2
    rw [ite_eq_left hA, weight_of_active (active_of_admits had), weight_of_active had.1,
      hprod, Real.exp_sub]
    field_simp
  · rw [ite_eq_right had]
    split_ifs with hA
    · by_cases ha : d.active E r γ
      · have hc : ∀ k ∈ memberList γ, g.compatible k := by
          intro k hk
          obtain ⟨j, hj⟩ := mem_memberList.mp hk
          exact hA.2 j k hj
        rw [weight_of_not, zero_div]
        intro hi
        have hslot : Collection.insert γ g (g.1.failures.min' hA.1) = Sum.inr g := by
          rw [insert_eq hA.1, Function.update_self]
        have hm := hi.2.2 g (mem_memberList.mpr ⟨_, hslot⟩)
        exact had ⟨ha, (hi.2.1.1 _ _ hslot).1, hm.1, hm.2, hc⟩
      · rw [weight_of_not ha, div_zero]
    · rfl

end SigmaModel.HistoryInverseExists
