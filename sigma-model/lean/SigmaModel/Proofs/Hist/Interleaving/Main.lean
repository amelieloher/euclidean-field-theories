module

public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Proofs.Hist.Interleaving.Commute

/-!
# `HistoryInterleaving.Stmt` (u.hist.interleave, P2:L1835–1845)

The restriction of a full run to the closed neighbourhood of a component of its failing
labels follows the pending rule there. Failures of different components have disjoint
patches, so the run may be applied component after component.
-/

public section

namespace SigmaModel.HistoryInterleaving

open Compact Hist

variable {X Y B J : Type} [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ} {block : X → B}
  {obsBlock : Y → B} {rules : J → MoveRule X Y B block obsBlock n} {budget : ℕ}

/-! ## The pending rule as a property of the list of attempts -/

/-- The pending set after one attempt; `S` is the initial set. -/
@[expose] noncomputable def step (rules : J → MoveRule X Y B block obsBlock n) (S A : Finset J)
    (a : Attempt rules) : Finset J :=
  match a.2 with
  | none => A.erase a.1
  | some _ => A ∪ (neighbours rules a.1 ∩ S)

/-- The list follows the pending rule from `A` up to exhaustion. -/
def Greedy (rules : J → MoveRule X Y B block obsBlock n) (S : Finset J) (prio : J → ℝ) :
    Finset J → List (Attempt rules) → Prop
  | A, [] => A = ∅
  | A, a :: l => a.1 ∈ A ∧
      (∀ k ∈ A, prio a.1 < prio k ∨ (prio a.1 = prio k ∧ a.1 ≤ k)) ∧
      Greedy rules S prio (step rules S A a) l

theorem greedy_iff (S : Finset J) (prio : J → ℝ) (l : List (Attempt rules)) (A : Finset J) :
    Greedy rules S prio A l ↔
      (∀ i (hi : i < l.length),
        (getElem l i hi).1 ∈ (l.take i).foldl (step rules S) A ∧
        ∀ k ∈ (l.take i).foldl (step rules S) A, prio (getElem l i hi).1 < prio k ∨
          (prio (getElem l i hi).1 = prio k ∧ (getElem l i hi).1 ≤ k)) ∧
      l.foldl (step rules S) A = ∅ := by
  induction l generalizing A with
  | nil => simp [Greedy]
  | cons a l ih =>
    rw [Greedy, ih]
    constructor
    · rintro ⟨ha, hm, hg, he⟩
      refine ⟨fun i hi => ?_, he⟩
      cases i with
      | zero => exact ⟨ha, hm⟩
      | succ i => exact hg i (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨hg, he⟩
      exact ⟨(hg 0 (Nat.succ_pos _)).1, (hg 0 (Nat.succ_pos _)).2,
        fun i hi => hg (i + 1) (Nat.succ_lt_succ hi), he⟩

omit [Fintype J] [LinearOrder J] in
theorem length_attempts (g : Word rules (budget := budget)) :
    g.attempts.length = g.1.2.1.val := List.length_ofFn

omit [Fintype J] [LinearOrder J] in
theorem getElem_attempts (g : Word rules (budget := budget)) (i : ℕ) (hi : i < g.attempts.length) :
    getElem g.attempts i hi = g.attempt ⟨i, (length_attempts g) ▸ hi⟩ :=
  List.getElem_ofFn _

theorem pending_eq (g : Word rules (budget := budget)) (k : ℕ) :
    g.pending k = (g.attempts.take k).foldl (step rules g.1.1) g.1.1 := rfl

theorem greedy_of_valid {g : Word rules (budget := budget)} (hg : g.Valid) :
    Greedy rules g.1.1 g.priority g.1.1 g.attempts := by
  rw [greedy_iff]
  refine ⟨fun i hi => ?_, ?_⟩
  · have h := hg.2.1 ⟨i, (length_attempts g) ▸ hi⟩
    rw [getElem_attempts g i hi]
    exact ⟨h.1, h.2.2⟩
  · have h := hg.2.2
    rwa [pending_eq, List.take_of_length_le (length_attempts g).le] at h

theorem valid_of_greedy {g : Word rules (budget := budget)}
    (hp : ∀ j ∈ g.1.1, 0 ≤ g.priority j ∧ g.priority j ≤ 1)
    (hs : ∀ i, (g.attempt i).2.isSome = (g.1.2.2 i).2)
    (hg : Greedy rules g.1.1 g.priority g.1.1 g.attempts) : g.Valid := by
  rw [greedy_iff] at hg
  refine ⟨hp, fun i => ?_, ?_⟩
  · have hi : i.val < g.attempts.length := by rw [length_attempts]; exact i.isLt
    have h := hg.1 i.val hi
    rw [getElem_attempts g i.val hi] at h
    exact ⟨h.1, hs i, h.2⟩
  · rw [pending_eq, List.take_of_length_le (length_attempts g).le]
    exact hg.2

/-- A pending run restricted to `A` is a pending run on `A`, if no failure outside `A` has a
neighbour in `A`. -/
theorem greedy_restrict {S A : Finset J} (hAS : A ⊆ S) {prio prio' : J → ℝ}
    (hp : ∀ k ∈ A, prio' k = prio k) (l : List (Attempt rules)) (T : Finset J)
    (hl : ∀ a ∈ l, a.2.isSome = true → a.1 ∉ A → Disjoint (neighbours rules a.1) A)
    (hg : Greedy rules S prio T l) :
    Greedy rules A prio' (T ∩ A) (l.filter fun a => decide (a.1 ∈ A)) := by
  induction l generalizing T with
  | nil =>
    change T = ∅ at hg
    change T ∩ A = ∅
    rw [hg, Finset.empty_inter]
  | cons a l ih =>
    obtain ⟨ha, hm, hg⟩ := hg
    have hl' : ∀ b ∈ l, b.2.isSome = true → b.1 ∉ A → Disjoint (neighbours rules b.1) A :=
      fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have ih := ih (step rules S T a) hl' hg
    by_cases haA : a.1 ∈ A
    · rw [List.filter_cons_of_pos (by simpa using haA)]
      refine ⟨Finset.mem_inter.mpr ⟨ha, haA⟩, fun k hk => ?_, ?_⟩
      · rw [hp _ haA, hp k (Finset.mem_inter.mp hk).2]
        exact hm k (Finset.mem_inter.mp hk).1
      · have h : step rules A (T ∩ A) a = step rules S T a ∩ A := by
          obtain ⟨j, m⟩ := a
          cases m with
          | none => exact (Finset.erase_inter j T A).symm
          | some m =>
            ext k
            have := @hAS k
            simp only [step, Finset.mem_union, Finset.mem_inter]
            tauto
        rw [h]
        exact ih
    · rw [List.filter_cons_of_neg (by simpa using haA)]
      have h : step rules S T a ∩ A = T ∩ A := by
        have hd := hl a List.mem_cons_self
        obtain ⟨j, m⟩ := a
        cases m with
        | none =>
          change T.erase j ∩ A = T ∩ A
          rw [Finset.erase_inter, Finset.erase_eq_of_notMem]
          exact fun h => haA (Finset.mem_inter.mp h).2
        | some m =>
          have hd := Finset.disjoint_left.mp (hd rfl haA)
          ext k
          have := @hd k
          simp only [step, Finset.mem_union, Finset.mem_inter]
          tauto
      rwa [h] at ih

/-! ## Restriction of a word -/

omit [Fintype J] in
theorem attempts_restrict (g : Word rules (budget := budget)) (A : Finset J) :
    (g.restrict A).attempts = g.attempts.filter fun a => decide (a.1 ∈ A) := by
  let positions := (List.finRange g.1.2.1.val).filter fun i => decide ((g.attempt i).1 ∈ A)
  have h : (g.restrict A).attempts = List.ofFn (g.attempt ∘ positions.get) := rfl
  have h' : g.attempts = (List.finRange g.1.2.1.val).map g.attempt := List.ofFn_eq_map
  rw [h, ← List.map_ofFn, List.ofFn_get, h', List.filter_map]
  rfl

omit [Fintype J] in
theorem priority_restrict (g : Word rules (budget := budget)) {A : Finset J} {k : J}
    (hk : k ∈ A) : (g.restrict A).priority k = g.priority k :=
  dite_eq_left hk

theorem valid_restrict {g : Word rules (budget := budget)} (hg : g.Valid) {A : Finset J}
    (hAS : A ⊆ g.1.1)
    (hl : ∀ a ∈ g.attempts, a.2.isSome = true → a.1 ∉ A → Disjoint (neighbours rules a.1) A) :
    (g.restrict A).Valid := by
  refine valid_of_greedy (fun k hk => ?_) (fun i => ?_) ?_
  · rw [priority_restrict g (show k ∈ A from hk)]
    exact hg.1 k (hAS hk)
  · exact (hg.2.1 _).2.1
  · have h := greedy_restrict hAS (prio' := (g.restrict A).priority)
      (fun k hk => priority_restrict g hk) g.attempts g.1.1 hl (greedy_of_valid hg)
    rw [Finset.inter_eq_right.mpr hAS, ← attempts_restrict] at h
    exact h

/-! ## Components of the failing labels -/

theorem squareAdjacent_comm (j k : J) :
    squareAdjacent rules j k ↔ squareAdjacent rules k j := by
  rw [squareAdjacent, squareAdjacent, Finset.inter_comm]

theorem self_mem_neighbours (j : J) : j ∈ neighbours rules j := by
  classical
  exact Finset.mem_insert_self _ _

/-- The step of a path of failing labels in the square of the graph. -/
def Link (g : Word rules (budget := budget)) (a b : J) : Prop :=
  a ∈ g.1.failures ∧ b ∈ g.1.failures ∧ squareAdjacent rules a b

theorem mem_component (g : Word rules (budget := budget)) (j k : J) :
    k ∈ g.component j ↔ k ∈ g.1.failures ∧ Relation.ReflTransGen (Link g) j k := by
  classical
  exact Finset.mem_filter

theorem self_mem_component {g : Word rules (budget := budget)} {j : J}
    (hj : j ∈ g.1.failures) : j ∈ g.component j :=
  (mem_component g j j).mpr ⟨hj, .refl⟩

theorem component_eq {g : Word rules (budget := budget)} {j k : J} (h : k ∈ g.component j) :
    g.component k = g.component j := by
  have hjk := ((mem_component g j k).mp h).2
  have hs : Function.swap (Link g) = Link g := by
    funext a b
    exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, (squareAdjacent_comm _ _).mp h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h2, h1, (squareAdjacent_comm _ _).mp h3⟩⟩
  have hkj : Relation.ReflTransGen (Link g) k j := by
    rw [← hs]
    exact Relation.reflTransGen_swap.mpr hjk
  ext x
  rw [mem_component, mem_component]
  exact and_congr_right fun _ => ⟨hjk.trans, hkj.trans⟩

theorem mem_component_of_link {g : Word rules (budget := budget)} {j a b : J}
    (hb : b ∈ g.component j) (ha : a ∈ g.1.failures) (h : squareAdjacent rules b a) :
    a ∈ g.component j := by
  obtain ⟨hbf, hjb⟩ := (mem_component g j b).mp hb
  exact (mem_component g j a).mpr ⟨ha, hjb.tail ⟨hbf, ha, h⟩⟩

/-- A failing label outside a component has no neighbour in its closed neighbourhood. -/
theorem disjoint_neighbours {g : Word rules (budget := budget)} {j a : J}
    (ha : a ∈ g.1.failures) (h : a ∉ g.component j) :
    Disjoint (neighbours rules a) (neighbourhood rules (g.component j)) := by
  refine Finset.disjoint_left.mpr fun k hka hk => h ?_
  obtain ⟨b, hb, hkb⟩ := Finset.mem_biUnion.mp hk
  exact mem_component_of_link hb ha ⟨k, Finset.mem_inter.mpr ⟨hkb, hka⟩⟩

theorem mem_neighbourhood_component {g : Word rules (budget := budget)} {j a : J}
    (ha : a ∈ g.1.failures) :
    a ∈ neighbourhood rules (g.component j) ↔ a ∈ g.component j := by
  refine ⟨fun h => ?_, fun h => Finset.mem_biUnion.mpr ⟨a, h, self_mem_neighbours a⟩⟩
  by_contra hc
  exact Finset.disjoint_left.mp (disjoint_neighbours ha hc) (self_mem_neighbours a) h

theorem mem_failures_of_isSome {g : Word rules (budget := budget)} (hg : g.Valid)
    {a : Attempt rules} (ha : a ∈ g.attempts) (hs : a.2.isSome = true) : a.1 ∈ g.1.failures := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  exact (hg.2.1 i).2.1.symm.trans hs

theorem valid_restrict_component {g : Word rules (budget := budget)} (hg : g.Valid)
    (hu : g.1.1 = Finset.univ) (j : J) :
    (g.restrict (neighbourhood rules (g.component j))).Valid := by
  refine valid_restrict hg (hu ▸ Finset.subset_univ _) fun a ha hs h => ?_
  have haf := mem_failures_of_isSome hg ha hs
  exact disjoint_neighbours haf fun hc => h ((mem_neighbourhood_component haf).mpr hc)

theorem valid_of_collection {g : Word rules (budget := budget)} (hg : g.Valid)
    (hu : g.1.1 = Finset.univ) {j : J} {h : Word rules (budget := budget)}
    (hj : g.collection j = Sum.inr h) : h.Valid := by
  classical
  unfold Word.collection at hj
  split_ifs at hj with hc
  cases hj
  exact valid_restrict_component hg hu j

/-! ## Recovery of the initial state -/

/-- The label of the slot of the component of `j`: its least member. -/
noncomputable def root (g : Word rules (budget := budget)) (j : J) : J :=
  if h : (g.component j).Nonempty then (g.component j).min' h else j

theorem root_spec {g : Word rules (budget := budget)} {j : J} (hj : j ∈ g.1.failures) :
    root g j ∈ g.component j ∧ ∀ k ∈ g.component j, root g j ≤ k := by
  have hne : (g.component j).Nonempty := ⟨j, self_mem_component hj⟩
  rw [root, dite_eq_left hne]
  exact ⟨Finset.min'_mem _ _, fun k hk => Finset.min'_le _ _ hk⟩

theorem mem_members_collection (g : Word rules (budget := budget)) (m : J) :
    m ∈ members g.collection ↔ m ∈ g.1.failures ∧ ∀ k ∈ g.component m, m ≤ k := by
  classical
  rw [members, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  unfold Word.collection
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false Bool.false_ne_true h

theorem root_mem_members {g : Word rules (budget := budget)} {j : J} (hj : j ∈ g.1.failures) :
    root g j ∈ members g.collection := by
  obtain ⟨hm, hle⟩ := root_spec hj
  rw [mem_members_collection, component_eq hm]
  exact ⟨((mem_component g j _).mp hm).1, hle⟩

theorem mem_component_iff_root {g : Word rules (budget := budget)} {j m : J}
    (hj : j ∈ g.1.failures) (hm : m ∈ members g.collection) :
    j ∈ g.component m ↔ root g j = m := by
  obtain ⟨hmf, hmin⟩ := (mem_members_collection g m).mp hm
  obtain ⟨hr, hrmin⟩ := root_spec hj
  constructor
  · intro h
    have e : g.component j = g.component m := component_eq h
    refine le_antisymm (hrmin m ?_) (hmin _ (e ▸ hr))
    rw [e]
    exact self_mem_component hmf
  · rintro rfl
    rw [component_eq hr]
    exact self_mem_component hj

theorem memberList_collection (g : Word rules (budget := budget)) :
    memberList g.collection = (members g.collection).sort.map
      fun m => g.restrict (neighbourhood rules (g.component m)) := by
  classical
  rw [memberList, ← List.filterMap_eq_map]
  refine List.filterMap_congr fun m hm => ?_
  have h := (mem_members_collection g m).mp ((Finset.mem_sort _).mp hm)
  simp only [Word.collection, ite_eq_left h]
  rfl

/-- Failures of different components commute. -/
theorem attemptMap_comm (hloc : ∀ j, (rules j).Local) {g : Word rules (budget := budget)}
    {a b : Attempt rules} (ha : a.2.isSome = true) (hb : b.2.isSome = true)
    (haf : a.1 ∈ g.1.failures) (hbf : b.1 ∈ g.1.failures) (hne : root g a.1 ≠ root g b.1)
    (z : Config X n × Config Y n) :
    attemptMap a (attemptMap b z) = attemptMap b (attemptMap a z) := by
  have hd : Disjoint (rules a.1).patch (rules b.1).patch := by
    classical
    refine Finset.disjoint_left.mpr fun x hxa hxb => hne ?_
    have hadj : adjacent rules b.1 a.1 := Finset.ne_empty_of_mem (Finset.mem_inter.mpr ⟨hxb, hxa⟩)
    have hsq : squareAdjacent rules a.1 b.1 :=
      ⟨a.1, Finset.mem_inter.mpr ⟨self_mem_neighbours _,
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)⟩⟩
    have h := component_eq (mem_component_of_link (self_mem_component haf) hbf hsq)
    simp only [root, h, dite_eq_left (show (g.component a.1).Nonempty from
      ⟨a.1, self_mem_component haf⟩)]
  obtain ⟨j, s⟩ := a
  obtain ⟨k, t⟩ := b
  cases s with
  | none => simp at ha
  | some s =>
    cases t with
    | none => simp at hb
    | some t => exact map_comm (hloc j) (hloc k) hd s t z

theorem runState_eq_flatMap (hloc : ∀ j, (rules j).Local) {g : Word rules (budget := budget)}
    (hg : g.Valid) (r : Config X n × Config Y n) :
    runState r g.attempts = runState r ((members g.collection).sort.reverse.flatMap
      fun m => (g.restrict (neighbourhood rules (g.component m))).attempts) := by
  rw [← runState_filter_isSome g.attempts, ← runState_filter_isSome (List.flatMap _ _),
    List.filter_flatMap]
  have hmem : ∀ a ∈ g.attempts.filter (fun a => a.2.isSome),
      a.2.isSome = true ∧ a.1 ∈ g.1.failures := fun a ha => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
    exact ⟨h2, mem_failures_of_isSome hg h1 h2⟩
  have h := foldl_flatMap_classes (fun z (a : Attempt rules) => attemptMap a z)
    (fun a => root g a.1) (members g.collection).sort.reverse
    (g.attempts.filter fun a => a.2.isSome) r
    (List.nodup_reverse.mpr (Finset.sort_nodup _ _))
    (fun a ha => List.mem_reverse.mpr ((Finset.mem_sort _).mpr
      (root_mem_members (hmem a ha).2)))
    (fun a ha b hb hne z => attemptMap_comm hloc (hmem a ha).1 (hmem b hb).1 (hmem a ha).2
      (hmem b hb).2 hne z)
  refine h.trans (congrArg (runState r) (List.flatMap_congr fun m hm => ?_))
  replace hm := (Finset.mem_sort _).mp (List.mem_reverse.mp hm)
  rw [attempts_restrict, List.filter_filter, List.filter_filter]
  refine List.filter_congr fun a ha => ?_
  cases hs : a.2.isSome
  · simp
  · have haf := mem_failures_of_isSome hg ha hs
    simp [mem_neighbourhood_component haf, mem_component_iff_root haf hm]

omit [Fintype J] [LinearOrder J] in
/-- Undoing a list of words, first member first, inverts the word applied last member first. -/
theorem foldl_undo_runState (hs : List (Word rules (budget := budget)))
    (r : Config X n × Config Y n) :
    hs.foldl (fun z w => w.undo z) (runState r (hs.reverse.flatMap Word.attempts)) = r := by
  induction hs generalizing r with
  | nil => rfl
  | cons w hs ih =>
    have h : runState r ((w :: hs).reverse.flatMap Word.attempts) =
        runState (runState r (hs.reverse.flatMap Word.attempts)) w.attempts := by
      simp [runState, List.foldl_append]
    rw [List.foldl_cons, h, Word.undo, foldl_reverse_symm_runState]
    exact ih r

theorem undo_collection_runState (hloc : ∀ j, (rules j).Local)
    {g : Word rules (budget := budget)} (hg : g.Valid) (r : Config X n × Config Y n) :
    Collection.undo g.collection (runState r g.attempts) = r := by
  have h := foldl_undo_runState (memberList g.collection) r
  rw [memberList_collection, ← List.map_reverse, List.flatMap_map] at h
  rw [Collection.undo, memberList_collection, runState_eq_flatMap hloc hg]
  exact h

end SigmaModel.HistoryInterleaving

namespace SigmaModel

/-- u.hist.interleave, P2:L1835–1845. -/
theorem HistoryInterleaving.proof : HistoryInterleaving.Stmt := by
  intro n _ C P c₀ cPath _ _ _ R _ _ X Y J _ _ _ _ _ _ d hd _ g hg hu
  exact ⟨fun j h hj => HistoryInterleaving.valid_of_collection hg hu hj,
    fun r => HistoryInterleaving.undo_collection_runState hd.locality hg r⟩

end SigmaModel
