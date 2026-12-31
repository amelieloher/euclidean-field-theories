module

public import SigmaModel.Defs.Hist.Words
public import SigmaModel.Proofs.Hist.ForcedLast.Run

/-!
# Shapes of labelled words, for `HistoryForcedLast.Stmt`
(P2:L1781–1839, x.hist.history).

The word of a shape, its restriction to a set of labels, the components of its
failures and the description of valid words by greedy runs.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryForcedLast

variable {X Y B J : Type} [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}
  {block : X → B} {obsBlock : Y → B}
  {rules : J → MoveRule X Y B block obsBlock n} {budget : ℕ}

set_option linter.unusedSectionVars false

/-- The letters (label, failed) of a shape. -/
def shapeWord (s : Shape J budget) : List (J × Bool) := List.ofFn s.2.2

/-- The shape of a word of letters with initial set `A`. -/
def mkShape (A : Finset J) (w : List (J × Bool)) (h : w.length ≤ budget) : Shape J budget :=
  (A, ⟨⟨w.length, Nat.lt_succ_of_le h⟩, w.get⟩)

theorem shapeWord_mkShape (A : Finset J) (w : List (J × Bool)) (h : w.length ≤ budget) :
    shapeWord (mkShape A w h) = w := List.ofFn_get w

theorem shape_ext {s t : Shape J budget} (h₁ : s.1 = t.1) (h₂ : shapeWord s = shapeWord t) :
    s = t := by
  obtain ⟨A, ⟨m, hm⟩, f⟩ := s
  obtain ⟨A', ⟨m', hm'⟩, f'⟩ := t
  obtain rfl : A = A' := h₁
  have h := List.ofFn_inj'.1 h₂
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h'
  rfl

theorem shapeWord_length (s : Shape J budget) : (shapeWord s).length = s.2.1.val :=
  List.length_ofFn

/-- The positions of a shape with label in `A`. -/
def positions (s : Shape J budget) (A : Finset J) : List (Fin s.2.1.val) :=
  (List.finRange s.2.1.val).filter fun i => decide ((s.2.2 i).1 ∈ A)

theorem positions_length (s : Shape J budget) (A : Finset J) :
    (positions s A).length ≤ budget := by
  unfold positions
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_finRange]
  exact Nat.le_of_lt_succ s.2.1.isLt

/-- The shape of `Word.restrict`. -/
def shapeRestrict (s : Shape J budget) (A : Finset J) : Shape J budget :=
  (A, ⟨⟨(positions s A).length, Nat.lt_succ_of_le (positions_length s A)⟩,
    fun i => s.2.2 ((positions s A).get i)⟩)

theorem shapeWord_restrict (s : Shape J budget) (A : Finset J) :
    shapeWord (shapeRestrict s A) = (shapeWord s).filter fun a => decide (a.1 ∈ A) := by
  have h1 : shapeWord (shapeRestrict s A) = (positions s A).map s.2.2 := by
    change List.ofFn (s.2.2 ∘ (positions s A).get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  have h2 : shapeWord s = (List.finRange s.2.1.val).map s.2.2 := by
    rw [shapeWord, List.ofFn_eq_map]
  rw [h1, h2, List.filter_map]
  rfl

theorem word_restrict_eq (g : Hist.Word rules (budget := budget)) (A : Finset J) :
    g.restrict A = ⟨shapeRestrict g.1 A,
      (fun j => g.priority j.val), fun i => g.2.2 ((positions g.1 A).get i)⟩ := rfl

theorem mem_failures (s : Shape J budget) (j : J) :
    j ∈ s.failures ↔ (j, true) ∈ shapeWord s := by
  unfold Shape.failures shapeWord
  rw [List.mem_ofFn', Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, Prod.ext rfl (Finset.mem_filter.1 hi).2⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hi]⟩, by rw [hi]⟩

theorem count_eq_countP (s : Shape J budget) :
    s.count = (shapeWord s).countP fun a => a.2 := by
  unfold Shape.count shapeWord
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
  change _ = ((List.finRange s.2.1.val).filter fun i => (s.2.2 i).2).length
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter,
    List.toFinset_finRange]

/-- The component of the failed labels of a shape. -/
noncomputable def shapeComponent (rules : J → MoveRule X Y B block obsBlock n)
    (s : Shape J budget) (j : J) : Finset J := by
  classical
  exact s.failures.filter fun k => Relation.ReflTransGen
    (fun a b => a ∈ s.failures ∧ b ∈ s.failures ∧ squareAdjacent rules a b) j k

open Classical in
/-- The label set of the collection slot `j` of a full word of shape `s`. -/
noncomputable def slotSet (rules : J → MoveRule X Y B block obsBlock n)
    (s : Shape J budget) (j : J) : Finset J :=
  if j ∈ s.failures ∧ ∀ k ∈ shapeComponent rules s j, j ≤ k then
    neighbourhood rules (shapeComponent rules s j)
  else ∅

theorem mem_neighbours (j k : J) :
    k ∈ neighbours rules j ↔ k = j ∨ adjacent rules j k := by
  classical
  unfold neighbours
  rw [Finset.mem_insert, Finset.mem_filter]
  simp

theorem self_mem_neighbours (j : J) : j ∈ neighbours rules j :=
  (mem_neighbours j j).2 (Or.inl rfl)

theorem neighbours_symm {j k : J} (h : k ∈ neighbours rules j) : j ∈ neighbours rules k := by
  rcases (mem_neighbours j k).1 h with rfl | h
  · exact h
  · refine (mem_neighbours k j).2 (Or.inr ?_)
    unfold adjacent at h ⊢
    rwa [Finset.inter_comm]

theorem mem_neighbourhood (A : Finset J) (k : J) :
    k ∈ neighbourhood rules A ↔ ∃ j ∈ A, k ∈ neighbours rules j := Finset.mem_biUnion

theorem mem_shapeComponent (s : Shape J budget) (j k : J) :
    k ∈ shapeComponent rules s j ↔ k ∈ s.failures ∧ Relation.ReflTransGen
      (fun a b => a ∈ s.failures ∧ b ∈ s.failures ∧ squareAdjacent rules a b) j k := by
  classical
  unfold shapeComponent
  rw [Finset.mem_filter]

theorem shapeComponent_subset (s : Shape J budget) (j : J) :
    shapeComponent rules s j ⊆ s.failures := fun _ h => ((mem_shapeComponent s j _).1 h).1

theorem self_mem_shapeComponent {s : Shape J budget} {j : J} (h : j ∈ s.failures) :
    j ∈ shapeComponent rules s j := (mem_shapeComponent s j j).2 ⟨h, .refl⟩

theorem squareAdjacent_symm {a b : J} (h : squareAdjacent rules a b) :
    squareAdjacent rules b a := by
  unfold squareAdjacent at h ⊢
  rwa [Finset.inter_comm]

theorem component_path_symm {s : Shape J budget} {j k : J}
    (h : Relation.ReflTransGen
      (fun a b => a ∈ s.failures ∧ b ∈ s.failures ∧ squareAdjacent rules a b) j k) :
    Relation.ReflTransGen
      (fun a b => a ∈ s.failures ∧ b ∈ s.failures ∧ squareAdjacent rules a b) k j := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head ⟨h.2.1, h.1, squareAdjacent_symm h.2.2⟩

/-- A failed label next to the neighbourhood of a component belongs to it. -/
theorem mem_component_of_meet {s : Shape J budget} {j k l : J}
    (hk : k ∈ shapeComponent rules s j) (hl : l ∈ s.failures)
    (h : squareAdjacent rules k l) : l ∈ shapeComponent rules s j := by
  have hk' := (mem_shapeComponent s j k).1 hk
  exact (mem_shapeComponent s j l).2 ⟨hl, hk'.2.tail ⟨hk'.1, hl, h⟩⟩

theorem failed_mem_component {s : Shape J budget} {j l : J}
    (hl : l ∈ s.failures) (h : l ∈ neighbourhood rules (shapeComponent rules s j)) :
    l ∈ shapeComponent rules s j := by
  obtain ⟨k, hk, hkl⟩ := (mem_neighbourhood _ _).1 h
  exact mem_component_of_meet hk hl
    ⟨l, Finset.mem_inter.2 ⟨hkl, self_mem_neighbours l⟩⟩

theorem shapeComponent_eq {s : Shape J budget} {j k : J} (hk : k ∈ shapeComponent rules s j) :
    shapeComponent rules s k = shapeComponent rules s j := by
  have h := ((mem_shapeComponent s j k).1 hk).2
  ext l
  rw [mem_shapeComponent, mem_shapeComponent]
  exact and_congr_right fun _ => ⟨fun h' => h.trans h',
    fun h' => (component_path_symm h).trans h'⟩

theorem component_connected {s : Shape J budget} {j : J} (h : j ∈ s.failures) :
    connected rules (shapeComponent rules s j) := by
  refine ⟨⟨j, self_mem_shapeComponent h⟩, fun a ha b hb => ?_⟩
  have key : ∀ c, Relation.ReflTransGen
      (fun a b => a ∈ s.failures ∧ b ∈ s.failures ∧ squareAdjacent rules a b) j c →
      c ∈ shapeComponent rules s j → Relation.ReflTransGen (fun a b =>
        a ∈ shapeComponent rules s j ∧ b ∈ shapeComponent rules s j ∧
          squareAdjacent rules a b) j c := by
    intro c hc
    induction hc with
    | refl => exact fun _ => .refl
    | @tail b c hb hbc ih =>
      intro hc
      have hbm : b ∈ shapeComponent rules s j := (mem_shapeComponent s j b).2 ⟨hbc.1, hb⟩
      exact (ih hbm).tail ⟨hbm, hc, hbc.2.2⟩
  have hp := fun c (hc : c ∈ shapeComponent rules s j) =>
    key c ((mem_shapeComponent s j c).1 hc).2 hc
  have back : ∀ c, Relation.ReflTransGen (fun a b => a ∈ shapeComponent rules s j ∧
      b ∈ shapeComponent rules s j ∧ squareAdjacent rules a b) j c → Relation.ReflTransGen
      (fun a b => a ∈ shapeComponent rules s j ∧ b ∈ shapeComponent rules s j ∧
        squareAdjacent rules a b) c j := by
    intro c hc
    induction hc with
    | refl => exact .refl
    | tail _ h ih => exact ih.head ⟨h.2.1, h.1, squareAdjacent_symm h.2.2⟩
  exact (back a (hp a ha)).trans (hp b hb)

/-- Restriction to the neighbourhood of a component keeps exactly its failures. -/
theorem failures_restrict_component (s : Shape J budget) (j : J) :
    (shapeRestrict s (neighbourhood rules (shapeComponent rules s j))).failures =
      shapeComponent rules s j := by
  ext k
  rw [mem_failures, shapeWord_restrict, List.mem_filter, decide_eq_true_eq, ← mem_failures]
  constructor
  · exact fun h => failed_mem_component h.1 h.2
  · exact fun h => ⟨shapeComponent_subset s j h,
      (mem_neighbourhood _ _).2 ⟨k, h, self_mem_neighbours k⟩⟩

/-- The slot sets of two different labels are disjoint. -/
theorem slotSet_disjoint (s : Shape J budget) :
    Pairwise (Function.onFun Disjoint (slotSet rules s)) := by
  intro i j hij
  change Disjoint (slotSet rules s i) (slotSet rules s j)
  unfold slotSet
  split
  swap
  · exact Finset.disjoint_empty_left _
  split
  swap
  · exact Finset.disjoint_empty_right _
  rename_i hi hj
  rw [Finset.disjoint_left]
  intro l hli hlj
  obtain ⟨a, ha, hal⟩ := (mem_neighbourhood _ _).1 hli
  obtain ⟨b, hb, hbl⟩ := (mem_neighbourhood _ _).1 hlj
  have hab : b ∈ shapeComponent rules s i :=
    mem_component_of_meet ha (shapeComponent_subset s j hb)
      ⟨l, Finset.mem_inter.2 ⟨hal, hbl⟩⟩
  have e : shapeComponent rules s i = shapeComponent rules s j :=
    (shapeComponent_eq hab).symm.trans (shapeComponent_eq hb)
  refine hij (le_antisymm (hi.2 j ?_) (hj.2 i ?_))
  · exact e ▸ self_mem_shapeComponent hj.1
  · exact e ▸ self_mem_shapeComponent hi.1

/-- Every failed label lies in the slot of the least label of its component. -/
theorem exists_slot {s : Shape J budget} {k : J} (hk : k ∈ s.failures) :
    ∃ j, neighbours rules k ⊆ slotSet rules s j := by
  have hne : (shapeComponent rules s k).Nonempty := ⟨k, self_mem_shapeComponent hk⟩
  have hm := Finset.min'_mem _ hne
  have e := shapeComponent_eq hm
  refine ⟨(shapeComponent rules s k).min' hne, ?_⟩
  unfold slotSet
  rw [ite_eq_left ⟨shapeComponent_subset s k hm,
    fun l hl => Finset.min'_le _ _ (e ▸ hl)⟩, e]
  exact fun l hl => (mem_neighbourhood _ _).2 ⟨k, self_mem_shapeComponent hk, hl⟩

theorem failed_slot {s : Shape J budget} {j k : J} (hk : k ∈ s.failures)
    (h : k ∈ slotSet rules s j) : neighbours rules k ⊆ slotSet rules s j := by
  revert h
  unfold slotSet
  split
  · intro h l hl
    exact (mem_neighbourhood _ _).2 ⟨k, failed_mem_component hk h, hl⟩
  · exact fun h => absurd h (Finset.notMem_empty _)

/-- The priority part and the letters of a valid word. -/
theorem valid_iff (g : Hist.Word rules (budget := budget)) :
    g.Valid ↔ (∀ j ∈ g.1.1, 0 ≤ g.priority j ∧ g.priority j ≤ 1) ∧
      (∀ i, (g.2.2 i).getRight?.isSome = (g.1.2.2 i).2) ∧
      Run (neighbours rules) g.priority g.1.1 g.1.1 (shapeWord g.1) := by
  unfold Hist.Word.Valid
  refine and_congr_right fun _ => ?_
  have hpend : (∀ i, (g.2.2 i).getRight?.isSome = (g.1.2.2 i).2) → ∀ k,
      g.pending k = ((shapeWord g.1).take k).foldl (nextSet (neighbours rules) g.1.1) g.1.1 := by
    intro hf k
    have e : g.attempts.map (fun a => (a.1, a.2.isSome)) = shapeWord g.1 := by
      unfold Hist.Word.attempts shapeWord
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext fun i => Prod.ext rfl (hf i))
    rw [← e, ← List.map_take, List.foldl_map]
    unfold Hist.Word.pending
    congr 1
    funext A a
    cases h : a.2 <;> simp [nextSet]
  have hlen := shapeWord_length g.1
  have hget : ∀ i : Fin (shapeWord g.1).length,
      (shapeWord g.1).get i = g.1.2.2 (i.cast hlen) := fun i => List.get_ofFn _ _
  have hfin : ∀ k, g.1.2.1.val ≤ k → (shapeWord g.1).take k = shapeWord g.1 := fun k hk =>
    List.take_of_length_le (hlen ▸ hk)
  rw [run_iff]
  constructor
  · rintro ⟨h, hend⟩
    have hf : ∀ i, (g.2.2 i).getRight?.isSome = (g.1.2.2 i).2 := fun i => (h i).2.1
    refine ⟨hf, fun i => ?_, ?_⟩
    · have hi := h (i.cast hlen)
      rw [hget, ← hpend hf]
      exact ⟨hi.1, hi.2.2⟩
    · rw [← hfin g.1.2.1.val le_rfl, ← hpend hf]
      exact hend
  · rintro ⟨hf, h, hend⟩
    refine ⟨fun i => ?_, ?_⟩
    · have hi := h (i.cast hlen.symm)
      rw [hget, ← hpend hf] at hi
      exact ⟨hi.1, hf i, hi.2⟩
    · rw [hpend hf, hfin _ le_rfl]
      exact hend

end SigmaModel.HistoryForcedLast
