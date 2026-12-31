module

public import SigmaModel.Proofs.Euclid.Trees.Expansion

/-!
# Subtree occurrence sets and decorated vertices
P2:L2633–2641. A vertex is identified by its nonempty subtree occurrence set.
-/

@[expose] public section

namespace SigmaModel.EuclidTreeExpansion

open Finset

noncomputable section

variable {α ι : Type} [DecidableEq α]

/-- The local data of a vertex. The incoming edge, when present, stores both
of its sites. Outgoing sites are indexed by the sets of child occurrences. -/
structure Node (α ι : Type) where
  group : Finset α
  direct : Finset α
  children : Finset (Finset α)
  site : children → ι
  incoming : Option (ι × ι)

/-- Classical equality suffices for the finite sets of decorated records. -/
instance nodeDecidableEq : DecidableEq (Node α ι) := Classical.decEq _

def Node.Valid (v : Node α ι) : Prop :=
  v.group.Nonempty ∧ v.direct ⊆ v.group ∧
  v.children.biUnion id = v.group \ v.direct ∧
  (↑v.children : Set (Finset α)).PairwiseDisjoint id ∧
  ∀ B ∈ v.children, B.Nonempty ∧ B ⊂ v.group

theorem Node.Valid.child_subset {v : Node α ι} (h : v.Valid)
    {B : Finset α} (hB : B ∈ v.children) : B ⊆ v.group \ v.direct := by
  rw [← h.2.2.1]
  exact subset_biUnion_of_mem id hB

theorem Node.Valid.two_children {v : Node α ι} (h : v.Valid)
    (hd : v.direct = ∅) : 2 ≤ v.children.card := by
  by_contra! hcard
  have hne : v.children.Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    have hg := h.2.2.1
    simp [he, hd] at hg
    exact h.1.ne_empty hg.symm
  obtain ⟨B, hB⟩ := hne
  have he : v.children = {B} :=
    eq_singleton_iff_unique_mem.mpr
      ⟨hB, fun C hC => card_le_one.mp (by omega : v.children.card ≤ 1) C hC B hB⟩
  have hg := h.2.2.1
  simp [he, hd] at hg
  exact (h.2.2.2.2 B hB).2.ne hg

/-- A set of decorated vertices, with the local partition equations and the
incidence relations required for the topological numbering. -/
structure Tree (J : Finset α) (left : Option ι) where
  nodes : Finset (Node α ι)
  root : Node α ι
  root_mem : root ∈ nodes
  root_group : root.group = J
  root_left : root.incoming.map Prod.fst = left
  valid : ∀ v ∈ nodes, v.Valid
  subset : ∀ v ∈ nodes, v.group ⊆ J
  group_inj : ∀ v ∈ nodes, ∀ w ∈ nodes, v.group = w.group → v = w
  child : ∀ v ∈ nodes, ∀ B : v.children,
    ∃ w ∈ nodes, w.group = B.val ∧ w.incoming.map Prod.fst = some (v.site B)
  parent : ∀ w ∈ nodes, w ≠ root →
    ∃! v : nodes, w.group ∈ v.val.children
  direct : ∀ a ∈ J, ∃! v : nodes, a ∈ v.val.direct
  card_bound : nodes.card ≤ 2 * J.card - 1

theorem Tree.root_nonempty {J : Finset α} {x : Option ι} (T : Tree J x) : J.Nonempty :=
  T.root_group ▸ (T.valid T.root T.root_mem).1

theorem Tree.root_eq {J : Finset α} {x : Option ι} (T : Tree J x)
    {v : Node α ι} (hv : v ∈ T.nodes) (h : v.group = J) : v = T.root :=
  T.group_inj v hv T.root T.root_mem (h.trans T.root_group.symm)

theorem Tree.not_root_child {J : Finset α} {x : Option ι} (T : Tree J x)
    {v : Node α ι} (hv : v ∈ T.nodes) : T.root.group ∉ v.children := by
  intro hm
  have hlt := card_lt_card ((T.valid v hv).2.2.2.2 _ hm).2
  have hle := card_le_card (T.subset v hv)
  rw [T.root_group] at hlt
  omega

variable (v : Node α ι) (C : ∀ B : v.children, Tree B.val (some (v.site B)))

def joinedNodes : Finset (Node α ι) :=
  insert v (v.children.attach.biUnion (fun B => (C B).nodes))

variable {v C}

theorem joinedNodes_mem {w : Node α ι} :
    w ∈ joinedNodes v C ↔ w = v ∨ ∃ B : v.children, w ∈ (C B).nodes := by
  simp [joinedNodes]

theorem joined_child_disjoint (hv : v.Valid) :
    (↑v.children.attach : Set v.children).PairwiseDisjoint (fun B => (C B).nodes) := by
  intro B _ D _ hBD
  apply Finset.disjoint_left.mpr
  intro w hwB hwD
  have hdis := hv.2.2.2.1 B.property D.property
    (fun h => hBD (Subtype.ext h))
  obtain ⟨a, ha⟩ := ((C B).valid w hwB).1
  exact Finset.disjoint_left.mp hdis ((C B).subset w hwB ha) ((C D).subset w hwD ha)

theorem joined_root_not_child (hv : v.Valid) (B : v.children) : v ∉ (C B).nodes := by
  intro hm
  have hle := card_le_card ((C B).subset v hm)
  have hlt := card_lt_card (hv.2.2.2.2 _ B.property).2
  omega

theorem joined_card (hv : v.Valid) :
    (joinedNodes v C).card ≤ 2 * v.group.card - 1 := by
  classical
  rw [joinedNodes, card_insert_of_notMem (by
    simp only [mem_biUnion, mem_attach, true_and, not_exists]
    exact joined_root_not_child (C := C) hv),
    card_biUnion (joined_child_disjoint (C := C) hv)]
  have hsum : ∑ B ∈ v.children.attach, (C B).nodes.card ≤
      ∑ B ∈ v.children.attach, (2 * B.val.card - 1) :=
    sum_le_sum fun B _ => (C B).card_bound
  have hpos : ∀ B : v.children, 0 < B.val.card :=
    fun B => card_pos.mpr (hv.2.2.2.2 _ B.property).1
  have hs : ∑ B ∈ v.children.attach, (2 * B.val.card - 1) + v.children.card =
      2 * (v.group.card - v.direct.card) := by
    calc
      _ = ∑ B ∈ v.children.attach, (2 * B.val.card - 1 + 1) := by
        rw [sum_add_distrib]
        simp
      _ = ∑ B ∈ v.children.attach, 2 * B.val.card := by
        apply sum_congr rfl
        intro B _
        have := hpos B
        omega
      _ = _ := by
        rw [← Finset.mul_sum, sum_attach]
        change 2 * (∑ B ∈ v.children, (id B).card) = _
        rw [← card_biUnion hv.2.2.2.1, hv.2.2.1, card_sdiff_of_subset hv.2.1]
  have hn := card_pos.mpr hv.1
  by_cases he : v.direct = ∅
  · have htwo := hv.two_children he
    simp [he] at hs
    omega
  · have hd := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    omega

theorem joined_subset {w : Node α ι} (hw : w ∈ joinedNodes v C) (hv : v.Valid) :
    w.group ⊆ v.group := by
  rcases joinedNodes_mem.mp hw with rfl | ⟨B, hB⟩
  · exact Subset.rfl
  · exact ((C B).subset w hB).trans (hv.2.2.2.2 _ B.property).2.le

theorem joined_valid {w : Node α ι} (hw : w ∈ joinedNodes v C) (hv : v.Valid) :
    w.Valid := by
  rcases joinedNodes_mem.mp hw with rfl | ⟨B, hB⟩
  · exact hv
  · exact (C B).valid w hB

theorem joined_group_inj (hv : v.Valid) {w u : Node α ι}
    (hw : w ∈ joinedNodes v C) (hu : u ∈ joinedNodes v C)
    (h : w.group = u.group) : w = u := by
  have hlt (B : v.children) (z : Node α ι) (hz : z ∈ (C B).nodes) :
      z.group.card < v.group.card :=
    (card_le_card ((C B).subset z hz)).trans_lt
      (card_lt_card (hv.2.2.2.2 _ B.property).2)
  rcases joinedNodes_mem.mp hw with rfl | ⟨B, hB⟩
  · rcases joinedNodes_mem.mp hu with rfl | ⟨D, hD⟩
    · rfl
    · have := hlt D u hD
      rw [h] at this
      omega
  · rcases joinedNodes_mem.mp hu with rfl | ⟨D, hD⟩
    · have := hlt B w hB
      rw [h] at this
      omega
    · have he : B = D := by
        by_contra hn
        have hd := hv.2.2.2.1 B.property D.property (fun e => hn (Subtype.ext e))
        obtain ⟨a, ha⟩ := ((C B).valid w hB).1
        exact Finset.disjoint_left.mp hd ((C B).subset w hB ha)
          ((C D).subset u hD (h ▸ ha))
      subst D
      exact (C B).group_inj w hB u hD h

theorem joined_child (hv : v.Valid) {w : Node α ι}
    (hw : w ∈ joinedNodes v C) (B : w.children) :
    ∃ u ∈ joinedNodes v C, u.group = B.val ∧ u.incoming.map Prod.fst = some (w.site B) := by
  rcases joinedNodes_mem.mp hw with rfl | ⟨D, hD⟩
  · exact ⟨(C B).root, joinedNodes_mem.mpr (Or.inr ⟨B, (C B).root_mem⟩),
      (C B).root_group, (C B).root_left⟩
  · obtain ⟨u, hu, hg, hi⟩ := (C D).child w hD B
    exact ⟨u, joinedNodes_mem.mpr (Or.inr ⟨D, hu⟩), hg, hi⟩

private theorem joined_in_child_eq (hv : v.Valid) {B D : v.children}
    {w : Node α ι} (hB : w ∈ (C B).nodes) (hD : w ∈ (C D).nodes) : B = D := by
  by_contra hn
  exact Finset.disjoint_left.mp
    (joined_child_disjoint (C := C) hv (mem_attach _ _) (mem_attach _ _) hn) hB hD

private theorem joined_parent_in_child (hv : v.Valid)
    {B D : v.children} {w u : Node α ι}
    (hw : w ∈ (C B).nodes) (hu : u ∈ (C D).nodes) (hp : w.group ∈ u.children) :
    B = D ∧ w ∈ (C D).nodes := by
  obtain ⟨z, hz, hg, _⟩ := (C D).child u hu ⟨w.group, hp⟩
  have he := joined_group_inj hv (joinedNodes_mem.mpr (Or.inr ⟨B, hw⟩))
    (joinedNodes_mem.mpr (Or.inr ⟨D, hz⟩)) hg.symm
  subst z
  exact ⟨joined_in_child_eq hv hw hz, hz⟩

private theorem joined_parent_root (hv : v.Valid) {B : v.children}
    {w : Node α ι} (hw : w ∈ (C B).nodes) (hp : w.group ∈ v.children) :
    w = (C B).root := by
  let D : v.children := ⟨w.group, hp⟩
  have he := joined_group_inj hv (joinedNodes_mem.mpr (Or.inr ⟨B, hw⟩))
    (joinedNodes_mem.mpr (Or.inr ⟨D, (C D).root_mem⟩)) (C D).root_group.symm
  have hD : B = D := joined_in_child_eq hv hw (he ▸ (C D).root_mem)
  rw [hD]
  exact he

theorem joined_parent (hv : v.Valid) {w : Node α ι}
    (hw : w ∈ joinedNodes v C) (hn : w ≠ v) :
    ∃! u : joinedNodes v C, w.group ∈ u.val.children := by
  obtain ⟨B, hB⟩ := (joinedNodes_mem.mp hw).resolve_left hn
  by_cases he : w = (C B).root
  · refine ⟨⟨v, joinedNodes_mem.mpr (Or.inl rfl)⟩, ?_, ?_⟩
    · rw [he, (C B).root_group]
      exact B.property
    · intro u hu
      apply Subtype.ext
      rcases joinedNodes_mem.mp u.property with h | ⟨D, hD⟩
      · exact h
      · have hBD := (joined_parent_in_child hv hB hD hu).1
        subst D
        exact False.elim ((C B).not_root_child hD (he ▸ hu))
  · obtain ⟨u, hu, huniq⟩ := (C B).parent w hB he
    refine ⟨⟨u.val, joinedNodes_mem.mpr (Or.inr ⟨B, u.property⟩)⟩, hu, ?_⟩
    intro z hz
    apply Subtype.ext
    rcases joinedNodes_mem.mp z.property with h | ⟨D, hD⟩
    · exact False.elim (he (joined_parent_root hv hB (h ▸ hz)))
    · have hBD := (joined_parent_in_child hv hB hD hz).1
      subst D
      exact congrArg (fun a : (C B).nodes => a.val) (huniq ⟨z.val, hD⟩ hz)

theorem joined_direct (hv : v.Valid) {a : α} (ha : a ∈ v.group) :
    ∃! w : joinedNodes v C, a ∈ w.val.direct := by
  by_cases hd : a ∈ v.direct
  · refine ⟨⟨v, joinedNodes_mem.mpr (Or.inl rfl)⟩, hd, ?_⟩
    intro w hw
    apply Subtype.ext
    rcases joinedNodes_mem.mp w.property with h | ⟨B, hB⟩
    · exact h
    · exact False.elim ((mem_sdiff.mp (hv.child_subset B.property
        ((C B).subset w.val hB (((C B).valid w.val hB).2.1 hw)))).2 hd)
  · have hm : a ∈ v.children.biUnion id := hv.2.2.1.symm ▸ mem_sdiff.mpr ⟨ha, hd⟩
    obtain ⟨B, hB, hmem⟩ := mem_biUnion.mp hm
    let child : v.children := ⟨B, hB⟩
    obtain ⟨w, hw, hu⟩ := (C child).direct a hmem
    refine ⟨⟨w.val, joinedNodes_mem.mpr (Or.inr ⟨child, w.property⟩)⟩, hw, ?_⟩
    intro z hz
    apply Subtype.ext
    rcases joinedNodes_mem.mp z.property with h | ⟨D, hD⟩
    · exact False.elim (hd (h ▸ hz))
    · have hDmem := (C D).subset z.val hD (((C D).valid z.val hD).2.1 hz)
      have he : D = child := by
        by_contra hn
        exact Finset.disjoint_left.mp (hv.2.2.2.1 D.property hB
          (fun h => hn (Subtype.ext h))) hDmem hmem
      subst D
      exact congrArg (fun a : (C child).nodes => a.val) (hu ⟨z.val, hD⟩ hz)

/-- Join a vertex to its disjoint child trees. -/
def join (hv : v.Valid) : Tree v.group (v.incoming.map Prod.fst) where
  nodes := joinedNodes v C
  root := v
  root_mem := joinedNodes_mem.mpr (Or.inl rfl)
  root_group := rfl
  root_left := rfl
  valid := fun _ hw => joined_valid hw hv
  subset := fun _ hw => joined_subset hw hv
  group_inj := fun _ hw _ hu => joined_group_inj hv hw hu
  child := fun _ hw => joined_child hv hw
  parent := fun _ hw => joined_parent hv hw
  direct := fun _ ha => joined_direct hv ha
  card_bound := joined_card hv

/-- Subtree records are recovered from their occurrence set. -/
theorem joined_filter (hv : v.Valid) (B : v.children) :
    (joinedNodes v C).filter (fun w => w.group ⊆ B.val) = (C B).nodes := by
  classical
  ext w
  simp only [mem_filter]
  constructor
  · rintro ⟨hw, hsub⟩
    rcases joinedNodes_mem.mp hw with rfl | ⟨D, hD⟩
    · exact False.elim ((hv.2.2.2.2 _ B.property).2.not_ge hsub)
    · have he : D = B := by
        by_contra hn
        have hdis := hv.2.2.2.1 D.property B.property (fun h => hn (Subtype.ext h))
        obtain ⟨a, ha⟩ := ((C D).valid w hD).1
        exact Finset.disjoint_left.mp hdis ((C D).subset w hD ha) (hsub ha)
      subst D
      exact hD
  · intro hw
    exact ⟨joinedNodes_mem.mpr (Or.inr ⟨B, hw⟩), (C B).subset w hw⟩

theorem joined_prod {R : Type} [CommMonoid R] (hv : v.Valid) (f : Node α ι → R) :
    ∏ w ∈ joinedNodes v C, f w = f v * ∏ B : v.children, ∏ w ∈ (C B).nodes, f w := by
  classical
  unfold joinedNodes
  rw [prod_insert (by
    simp only [mem_biUnion, mem_attach, true_and, not_exists]
    exact joined_root_not_child (C := C) hv),
    prod_biUnion (joined_child_disjoint (C := C) hv), ← univ_eq_attach]

end

end SigmaModel.EuclidTreeExpansion
