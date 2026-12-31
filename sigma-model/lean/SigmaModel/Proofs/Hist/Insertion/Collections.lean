module

public import SigmaModel.Proofs.Hist.Insertion.Moves
public import SigmaModel.Statements.Hist.Law

/-!
# `HistoryInsertionSmallness`: collections (P2:L2228–2233)

Several histories are inserted one after another, and each insertion keeps the drop of
`HistoryInverseSupport`. A block is moved by at most one member of a valid collection, and
the number of attempts which move it is at most the count of that member.
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

/-- The counts of the members which move the block `o`. -/
@[expose] def load (η : d.Collection) (o : Site R R) : ℕ :=
  ∑ j, Sum.elim (fun _ => 0) (fun g : d.Word => if o ∈ g.moving then g.1.count else 0) (η j)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem mem_memberList {η : d.Collection} {g : d.Word} :
    g ∈ memberList η ↔ ∃ j, η j = Sum.inr g := by
  simp only [memberList, List.mem_filterMap, Finset.mem_sort, members, Finset.mem_filter,
    Finset.mem_univ, true_and, Sum.getRight?_eq_some_iff]
  constructor
  · rintro ⟨j, _, h⟩
    exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    exact ⟨j, by rw [h]; rfl, h⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem memberList_sum (η : d.Collection) (F : d.Word → ℕ) :
    ((memberList η).map F).sum = ∑ j, Sum.elim (fun _ => 0) F (η j) := by
  have h : ∀ l : List J, ((l.filterMap fun j => (η j).getRight?).map F).sum =
      (l.map fun j => Sum.elim (fun _ => 0) F (η j)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
        rcases h : η a with u | g
        · simp [h, ih]
        · simp [h, ih]
  rw [memberList, h, ((Finset.sort_perm_toList (members η) (· ≤ ·)).map _).sum_eq,
    Finset.sum_map_toList]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  rcases h : η j with u | g
  · rfl
  · exact absurd (by simp [members, h]) hj

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
private theorem word_filter [Fintype J] {g : d.Word} (hg : g.Valid) (o : Site R R) :
    (g.attempts.filter (keep d o)).length ≤ if o ∈ g.moving then g.1.count else 0 := by
  have hlen : (g.attempts.filter (keep d o)).length =
      (Finset.univ.filter fun i => keep d o (g.attempt i) = true).card := by
    rw [Word.attempts, List.ofFn_eq_map, List.filter_map, List.length_map, Finset.card_def,
      Finset.filter_val, Fin.univ_def]
    simp only [Multiset.filter_coe, Multiset.coe_card]
    congr 2
  have hflag : ∀ i, keep d o (g.attempt i) = true →
      (g.1.2.2 i).2 = true ∧ o ∈ g.moving := by
    intro i hi
    rw [keep, Bool.and_eq_true, decide_eq_true_eq] at hi
    have h1 : (g.1.2.2 i).2 = true := (hg.2.1 i).2.1.symm.trans hi.1
    refine ⟨h1, ?_⟩
    rw [Word.moving, Finset.mem_biUnion]
    refine ⟨(g.attempt i).1, ?_, hi.2⟩
    rw [Shape.failures, Finset.mem_image]
    exact ⟨i, by simp [h1], rfl⟩
  rw [hlen]
  split_ifs with ho
  · rw [Shape.count]
    refine Finset.card_le_card fun i hi => ?_
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, (hflag i hi.2).1⟩
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ hi => ho (hflag i hi).2

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The attempts of a valid collection which move `o` are counted by its load. -/
theorem filter_length_le {η : d.Collection} (hη : ∀ g ∈ memberList η, g.Valid)
    (o : Site R R) : ((moves d η).filter (keep d o)).length ≤ load η o := by
  rw [moves, List.filter_flatMap, List.length_flatMap, load, ← memberList_sum]
  refine List.sum_le_sum fun g hg => ?_
  rw [List.filter_reverse, List.length_reverse]
  exact word_filter (hη g hg) o

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem failures_subset (g : d.Word) (hg : g.IsHistory d.cap) : g.1.failures ⊆ g.1.1 := by
  intro j hj
  rw [hg.2.2.1, Hist.neighbourhood, Finset.mem_biUnion]
  exact ⟨j, hj, by classical exact Finset.mem_insert_self _ _⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem moving_subset_sites (hloc : ∀ j, (d.rules j).Local) (g : d.Word)
    (hg : g.IsHistory d.cap) : g.moving ⊆ g.sites := by
  intro o ho
  rw [Word.moving, Finset.mem_biUnion] at ho
  obtain ⟨j, hj, ho⟩ := ho
  rw [Word.sites, Finset.mem_biUnion]
  exact ⟨j, failures_subset g hg hj, (hloc j).1 ho⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Compatible histories do not move a common block. -/
theorem moving_disjoint (hloc : ∀ j, (d.rules j).Local) {g h : d.Word}
    (hg : g.IsHistory d.cap) (hh : h.IsHistory d.cap) (hc : g.compatible h) {o : Site R R}
    (hog : o ∈ g.moving) : o ∉ h.moving := by
  intro hoh
  rw [Word.moving, Finset.mem_biUnion] at hog hoh
  obtain ⟨j, hj, hoj⟩ := hog
  obtain ⟨k, hk, hok⟩ := hoh
  have hadj : adjacent d.rules j k := by
    rw [adjacent, ← Finset.nonempty_iff_ne_empty]
    exact ⟨o, Finset.mem_inter.2 ⟨(hloc j).1 hoj, (hloc k).1 hok⟩⟩
  have hkg : k ∈ g.1.1 := by
    rw [hg.2.2.1, Hist.neighbourhood, Finset.mem_biUnion]
    refine ⟨j, hj, ?_⟩
    classical
    exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩)
  exact Finset.disjoint_left.1 hc hkg (failures_subset h hh hk)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- At most one member moves a given block. -/
theorem load_slot (hloc : ∀ j, (d.rules j).Local) {η : d.Collection}
    (hη : Collection.Valid d.cap η) (o : Site R R) (h0 : load η o ≠ 0) :
    ∃ j g, η j = Sum.inr g ∧ o ∈ g.moving ∧ load η o = g.1.count := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  rcases h : η j with u | g
  · exact absurd (by rw [h]; rfl) hj
  rw [h] at hj
  have ho : o ∈ g.moving := by
    by_contra ho
    exact hj (ite_eq_right ho)
  refine ⟨j, g, h, ho, ?_⟩
  rw [load, Finset.sum_eq_single j]
  · rw [h]
    exact ite_eq_left ho
  · intro k _ hk
    rcases h' : η k with u | g'
    · rfl
    exact ite_eq_right (moving_disjoint hloc (hη.1 j g h).1 (hη.1 k g' h').1
      (hη.2 j k g g' hk.symm h h') ho)
  · exact fun hj' => absurd (Finset.mem_univ _) hj'

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem insert_facts {η : d.Collection} (hη : Collection.Valid d.cap η) {g : d.Word}
    (hg : g.IsHistory d.cap) (hc : ∀ h ∈ memberList η, g.compatible h) :
    Collection.Valid d.cap (Collection.insert η g) ∧
      (∀ h ∈ memberList (Collection.insert η g), h = g ∨ h ∈ memberList η) ∧
      ∀ o, load (Collection.insert η g) o =
        load η o + if o ∈ g.moving then g.1.count else 0 := by
  have hne : g.1.failures.Nonempty := hg.2.1.1
  set j₀ := g.1.failures.min' hne with hj₀
  have hmin : j₀ ∈ g.1.failures := Finset.min'_mem _ _
  have hins : Collection.insert η g = Function.update η j₀ (Sum.inr g) := by
    rw [Collection.insert, dite_eq_left hne]
  have hempty : ∀ u, η j₀ = u → u = Sum.inl () := by
    intro u hu
    rcases u with u | h
    · rfl
    have hh := hη.1 j₀ h hu
    exact absurd (failures_subset h hh.1 hh.2.1) (Finset.disjoint_left.1
      (hc h (mem_memberList.2 ⟨j₀, hu⟩)) (failures_subset g hg hmin))
  rw [hins]
  refine ⟨⟨fun j h hj => ?_, fun j k g₁ g₂ hjk h1 h2 => ?_⟩, fun h hh => ?_, fun o => ?_⟩
  · rcases eq_or_ne j j₀ with rfl | hjj
    · rw [Function.update_self] at hj
      obtain rfl := Sum.inr.inj hj
      exact ⟨hg, hmin, fun k hk => Finset.min'_le _ _ hk⟩
    · rw [Function.update_of_ne hjj] at hj
      exact hη.1 j h hj
  · rcases eq_or_ne j j₀ with rfl | hjj
    · rw [Function.update_self] at h1
      rw [Function.update_of_ne hjk.symm] at h2
      obtain rfl := Sum.inr.inj h1
      exact hc g₂ (mem_memberList.2 ⟨k, h2⟩)
    · rw [Function.update_of_ne hjj] at h1
      rcases eq_or_ne k j₀ with rfl | hkj
      · rw [Function.update_self] at h2
        obtain rfl := Sum.inr.inj h2
        exact Disjoint.symm (hc g₁ (mem_memberList.2 ⟨j, h1⟩))
      · rw [Function.update_of_ne hkj] at h2
        exact hη.2 j k g₁ g₂ hjk h1 h2
  · obtain ⟨j, hj⟩ := mem_memberList.1 hh
    rcases eq_or_ne j j₀ with rfl | hjj
    · rw [Function.update_self] at hj
      exact Or.inl (Sum.inr.inj hj).symm
    · rw [Function.update_of_ne hjj] at hj
      exact Or.inr (mem_memberList.2 ⟨j, hj⟩)
  · have h0 : η j₀ = Sum.inl () := hempty _ rfl
    simp only [load]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀),
      ← Finset.sum_erase_add _ (fun j => Sum.elim (fun _ => 0)
        (fun g : d.Word => if o ∈ g.moving then g.1.count else 0) (η j))
        (Finset.mem_univ j₀), Function.update_self, h0]
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The conclusion of `HistoryInverseSupport` for one state. -/
@[expose] def Drop (d : StepData X Y (Site R R) J n) (c₀ : ℝ) (r : State X Y n) : Prop :=
  ∀ γ : d.Collection, Collection.Valid d.cap γ →
    (∀ g ∈ memberList γ, r ∈ d.closedSupport g) →
    Collection.undo γ r ∈ d.chart ∧
    ∀ g : d.Word, g.IsHistory d.cap → r ∈ d.closedSupport g →
      (∀ h ∈ memberList γ, g.compatible h) →
      Collection.undo (Collection.insert γ g) r ∈ d.chart ∧
      c₀ * g.1.count ≤
        d.energy (Collection.undo (Collection.insert γ g) r) -
        d.energy (Collection.undo γ r)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- P2:L2228–2231: the drops of several inserted histories add. -/
theorem insert_list {c₀ : ℝ} {r : State X Y n} (hdrop : Drop d c₀ r) (l : List d.Word)
    (hl : ∀ g ∈ l, g.IsHistory d.cap ∧ r ∈ d.closedSupport g)
    (hp : l.Pairwise fun g h => g.compatible h) (γ : d.Collection)
    (hγ : Collection.Valid d.cap γ) (hs : ∀ h ∈ memberList γ, r ∈ d.closedSupport h)
    (hc : ∀ g ∈ l, ∀ h ∈ memberList γ, g.compatible h) :
    Collection.Valid d.cap (l.foldl Collection.insert γ) ∧
      (∀ h ∈ memberList (l.foldl Collection.insert γ), r ∈ d.closedSupport h) ∧
      c₀ * ((l.map fun g => g.1.count).sum : ℕ) ≤
        d.energy (Collection.undo (l.foldl Collection.insert γ) r) -
          d.energy (Collection.undo γ r) ∧
      ∀ o, load (l.foldl Collection.insert γ) o =
        load γ o + (l.map fun g => if o ∈ g.moving then g.1.count else 0).sum := by
  induction l generalizing γ with
  | nil => exact ⟨hγ, hs, by simp, fun o => by simp⟩
  | cons g l ih =>
      have hg := hl g List.mem_cons_self
      have hgc := hc g List.mem_cons_self
      obtain ⟨hv, hm, hload⟩ := insert_facts hγ hg.1 hgc
      have hs' : ∀ h ∈ memberList (Collection.insert γ g), r ∈ d.closedSupport h := by
        intro h hh
        rcases hm h hh with rfl | hh
        exacts [hg.2, hs h hh]
      rw [List.pairwise_cons] at hp
      have hc' : ∀ a ∈ l, ∀ h ∈ memberList (Collection.insert γ g), a.compatible h := by
        intro a ha h hh
        rcases hm h hh with rfl | hh
        · exact Disjoint.symm (hp.1 a ha)
        · exact hc a (List.mem_cons_of_mem _ ha) h hh
      obtain ⟨h1, h2, h3, h4⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) hp.2
        (Collection.insert γ g) hv hs' hc'
      have hstep := (((hdrop γ hγ hs).2 g hg.1 hg.2 hgc)).2
      refine ⟨h1, h2, ?_, fun o => ?_⟩
      · rw [List.foldl_cons, List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
        linarith
      · rw [List.foldl_cons, h4, hload, List.map_cons, List.sum_cons, add_assoc]

end SigmaModel.HistoryInsertionSmallness
