module

public import SigmaModel.Proofs.Euclid.Trees.Nodes
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Topological numbering of decorated response trees
P2:L2633–2641. Ordering by decreasing subtree cardinality places every parent
before its children.
-/

@[expose] public section

namespace SigmaModel.EuclidTreeExpansion

open Finset

noncomputable section

variable {ι : Type} {n v : ℕ}

/-- A numbering of the vertices in decreasing subtree cardinality. -/
structure Numbering (v : ℕ) (T : Tree (univ : Finset (Fin n)) (none : Option ι)) where
  enum : Fin v ≃ T.nodes
  descending : Antitone (fun k => (enum k).val.group.card)

variable {T : Tree (univ : Finset (Fin n)) (none : Option ι)} (P : Numbering v T)

def Tree.numbering (T : Tree (univ : Finset (Fin n)) (none : Option ι)) :
    Numbering T.nodes.card T where
  enum := (Tuple.sort (fun k => (OrderDual.toDual
    (T.nodes.equivFin.symm k).val.group.card))).trans T.nodes.equivFin.symm
  descending := Tuple.monotone_sort (fun k => (OrderDual.toDual
    (T.nodes.equivFin.symm k).val.group.card))

abbrev Numbering.node (k : Fin v) : Node (Fin n) ι := (P.enum k).val

theorem Numbering.mem (k : Fin v) : P.node k ∈ T.nodes := (P.enum k).property

theorem Numbering.valid (k : Fin v) : (P.node k).Valid := T.valid _ (P.mem k)

theorem Numbering.node_injective : Function.Injective P.node :=
  fun _ _ h => P.enum.injective (Subtype.ext h)

theorem Numbering.root_zero {k : Fin v} (h : P.node k = T.root) : k.val = 0 := by
  let z : Fin v := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
  have hle : k.val ≤ z.val := by
    have hcard := P.descending (show z ≤ k from Nat.zero_le _)
    change (P.node k).group.card ≤ (P.node z).group.card at hcard
    rw [h, T.root_group] at hcard
    have he : (P.node z).group = univ :=
      eq_of_subset_of_card_le (T.subset _ (P.mem z)) hcard
    have hz : P.node z = T.root := T.root_eq (P.mem z) he
    exact le_of_eq (congrArg Fin.val (P.node_injective (h.trans hz.symm)))
  exact Nat.eq_zero_of_le_zero hle

theorem Numbering.root_iff_zero (k : Fin v) : P.node k = T.root ↔ k.val = 0 := by
  refine ⟨P.root_zero, fun hk => ?_⟩
  let z := P.enum.symm ⟨T.root, T.root_mem⟩
  have hz : P.node z = T.root := congrArg Subtype.val (P.enum.apply_symm_apply _)
  have he : k = z := Fin.ext (hk.trans (P.root_zero hz).symm)
  exact he ▸ hz

def Numbering.parent (k : Fin v) : Fin v :=
  if hk : P.node k = T.root then k
  else P.enum.symm (Classical.choose (T.parent _ (P.mem k) hk))

theorem Numbering.parent_root {k : Fin v} (hk : k.val = 0) :
    P.parent k = k := dite_eq_left ((P.root_iff_zero k).mpr hk)

theorem Numbering.parent_mem (e : EuclidTreeEdge v) :
    (P.node e.val).group ∈ (P.node (P.parent e.val)).children := by
  have hne : P.node e.val ≠ T.root := fun h => Nat.ne_of_gt e.property (P.root_zero h)
  unfold Numbering.parent
  rw [dite_eq_right hne]
  simp only [Numbering.node, Equiv.apply_symm_apply]
  exact (Classical.choose_spec (T.parent _ (P.mem e.val) hne)).1

theorem Numbering.parent_lt (e : EuclidTreeEdge v) :
    P.parent e.val < e.val := by
  have hlt := card_lt_card ((P.valid (P.parent e.val)).2.2.2.2 _
    (P.parent_mem e)).2
  by_contra! hn
  exact (not_le_of_gt hlt) (P.descending hn)

theorem Numbering.parent_iff (e : EuclidTreeEdge v) (k : Fin v) :
    P.parent e.val = k ↔ (P.node e.val).group ∈ (P.node k).children := by
  constructor
  · intro h
    simpa only [h] using P.parent_mem e
  · intro h
    have hn : P.node e.val ≠ T.root := fun he => Nat.ne_of_gt e.property (P.root_zero he)
    unfold Numbering.parent
    rw [dite_eq_right hn]
    apply P.enum.injective
    simp only [Equiv.apply_symm_apply]
    exact ((Classical.choose_spec (T.parent _ (P.mem e.val) hn)).2 (P.enum k) h).symm

/-- For each vertex, the children are in bijection with its outgoing edges. -/
def Numbering.childEquiv (k : Fin v) :
    {e : EuclidTreeEdge v // P.parent e.val = k} ≃ (P.node k).children :=
  Equiv.ofBijective (fun e => ⟨(P.node e.val.val).group, (P.parent_iff e.val k).mp e.property⟩)
    (by
      constructor
      · intro e f h
        have he := congrArg Subtype.val h
        have hn := T.group_inj _ (P.mem e.val.val) _ (P.mem f.val.val) he
        exact Subtype.ext (Subtype.ext (P.node_injective hn))
      · intro B
        obtain ⟨w, hw, hg, _⟩ := T.child _ (P.mem k) B
        let j := P.enum.symm ⟨w, hw⟩
        have hj : P.node j = w := congrArg Subtype.val (P.enum.apply_symm_apply _)
        have hne : 0 < j.val := by
          by_contra! h
          have he := (P.root_iff_zero j).mpr (Nat.eq_zero_of_le_zero h)
          have hp : T.root.group ∈ (P.node k).children := by
            rw [← he, hj, hg]
            exact B.property
          exact T.not_root_child (P.mem k) hp
        let e : EuclidTreeEdge v := ⟨j,hne⟩
        have hm : (P.node j).group ∈ (P.node k).children := by rw [hj, hg]; exact B.property
        refine ⟨⟨e, (P.parent_iff e k).mpr hm⟩, Subtype.ext ?_⟩
        change (P.node j).group = B.val
        rw [hj, hg])

def Numbering.loc (a : Fin n) : Fin v :=
  P.enum.symm (Classical.choose (T.direct a (mem_univ _)))

theorem Numbering.loc_iff (a : Fin n) (k : Fin v) :
    P.loc a = k ↔ a ∈ (P.node k).direct := by
  unfold Numbering.loc
  constructor
  · intro h
    have he : Classical.choose (T.direct a (mem_univ _)) = P.enum k :=
      by rw [← h, Equiv.apply_symm_apply]
    rw [← show (Classical.choose (T.direct a (mem_univ _))).val = P.node k from
      congrArg Subtype.val he]
    exact (Classical.choose_spec (T.direct a (mem_univ _))).1
  · intro h
    rw [← (Classical.choose_spec (T.direct a (mem_univ a))).2 (P.enum k) h,
      Equiv.symm_apply_apply]

theorem Numbering.input_exists (e : EuclidTreeEdge v) :
    ∃ p : ι × ι, (P.node e.val).incoming = some p := by
  obtain ⟨w, hw, hg, hi⟩ := T.child _ (P.mem (P.parent e.val))
    ⟨(P.node e.val).group, P.parent_mem e⟩
  have he := T.group_inj _ hw _ (P.mem e.val) hg
  rw [he] at hi
  cases h : (P.node e.val).incoming with
  | none => simp [h] at hi
  | some p => exact ⟨p, rfl⟩

def Numbering.input (e : EuclidTreeEdge v) : ι × ι :=
  Classical.choose (P.input_exists e)

theorem Numbering.input_eq (e : EuclidTreeEdge v) :
    (P.node e.val).incoming = some (P.input e) :=
  Classical.choose_spec (P.input_exists e)

def Numbering.left (e : EuclidTreeEdge v) : ι := (P.input e).1

def Numbering.right (e : EuclidTreeEdge v) : ι := (P.input e).2

theorem Numbering.site_eq (k : Fin v) (e : {e : EuclidTreeEdge v // P.parent e.val = k}) :
    (P.node k).site (P.childEquiv k e) = P.left e.val := by
  obtain ⟨w, hw, hg, hi⟩ := T.child _ (P.mem k) (P.childEquiv k e)
  have he := T.group_inj _ hw _ (P.mem e.val.val) hg
  rw [he, P.input_eq e.val] at hi
  exact (Option.some.inj hi).symm

theorem Numbering.root_input (k : Fin v) (hk : k.val = 0) :
    (P.node k).incoming = none := by
  rw [(P.root_iff_zero k).mpr hk]
  have h := T.root_left
  cases he : T.root.incoming <;> simp [he] at h ⊢

theorem Numbering.treeValid
    (hroot : ∀ i : Fin n, i.val = n - 1 → i ∈ T.root.direct) :
    EuclidTreeValid P.parent P.loc := by
  classical
  refine ⟨fun k hk => P.parent_root hk, fun e => P.parent_lt e, ?_, ?_⟩
  · intro i hi
    have h := (P.loc_iff i (P.enum.symm ⟨T.root,T.root_mem⟩)).mpr (by
      change i ∈ (P.enum (P.enum.symm ⟨T.root,T.root_mem⟩)).val.direct
      rw [Equiv.apply_symm_apply]
      exact hroot i hi)
    rw [h]
    apply P.root_zero
    exact congrArg Subtype.val (P.enum.apply_symm_apply _)
  · intro k _ hk
    have hd : (P.node k).direct = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun i hi => hk i ((P.loc_iff i k).mpr hi))
    have hc := (P.valid k).two_children hd
    have he := Fintype.card_congr (P.childEquiv k)
    rw [Fintype.card_subtype, Fintype.card_coe] at he
    exact he.symm ▸ hc

theorem Numbering.children_iff (k : Fin v) (B : Finset (Fin n)) :
    B ∈ (P.node k).children ↔
      ∃ e : EuclidTreeEdge v, P.parent e.val = k ∧ (P.node e.val).group = B := by
  constructor
  · intro h
    let b : (P.node k).children := ⟨B,h⟩
    let e := (P.childEquiv k).symm b
    refine ⟨e.val, e.property, ?_⟩
    exact congrArg Subtype.val ((P.childEquiv k).apply_symm_apply b)
  · rintro ⟨e,he,hg⟩
    exact hg ▸ (P.parent_iff e k).mp he

theorem Numbering.group_iff (k : Fin v) (a : Fin n) :
    a ∈ (P.node k).group ↔ P.loc a = k ∨
      ∃ e : EuclidTreeEdge v, P.parent e.val = k ∧ a ∈ (P.node e.val).group := by
  rw [P.loc_iff]
  have h := P.valid k
  constructor
  · intro ha
    by_cases hd : a ∈ (P.node k).direct
    · exact Or.inl hd
    · have hm : a ∈ (P.node k).children.biUnion id :=
        h.2.2.1.symm ▸ mem_sdiff.mpr ⟨ha, hd⟩
      obtain ⟨B,hB,haB⟩ := mem_biUnion.mp hm
      obtain ⟨e,he,hg⟩ := (P.children_iff k B).mp hB
      exact Or.inr ⟨e,he,hg.symm ▸ haB⟩
  · rintro (hd | ⟨e,he,ha⟩)
    · exact h.2.1 hd
    · exact (mem_sdiff.mp (h.child_subset ((P.parent_iff e k).mp he) ha)).1

private theorem node_ext {b c : Node (Fin n) ι} (hg : b.group = c.group)
    (hd : b.direct = c.direct) (hc : b.children = c.children)
    (hi : b.incoming = c.incoming)
    (hs : ∀ B : b.children, b.site B = c.site ⟨B.val, hc ▸ B.property⟩) : b = c := by
  cases b
  cases c
  simp only at hg hd hc hi hs
  subst_vars
  congr
  funext B
  exact hs B

variable {S : Tree (univ : Finset (Fin n)) (none : Option ι)} (Q : Numbering v S)

/-- A vertex's subtree occurrences are determined from locations and parents,
working backwards from the last vertex. -/
theorem Numbering.recover_groups (hp : P.parent = Q.parent) (hl : P.loc = Q.loc) :
    ∀ k, (P.node k).group = (Q.node k).group := by
  intro k
  induction h : v - k.val using Nat.strong_induction_on generalizing k with
  | h j ih =>
    ext a
    rw [P.group_iff, Q.group_iff, hp, hl]
    apply or_congr_right
    constructor
    · rintro ⟨e,he,hm⟩
      have hlt := Q.parent_lt e
      rw [he] at hlt
      have hdec : v - e.val.val < j := by
        have := e.val.isLt
        change k.val < e.val.val at hlt
        omega
      exact ⟨e,he,ih _ hdec e.val rfl ▸ hm⟩
    · rintro ⟨e,he,hm⟩
      have hlt := Q.parent_lt e
      rw [he] at hlt
      have hdec : v - e.val.val < j := by
        have := e.val.isLt
        change k.val < e.val.val at hlt
        omega
      exact ⟨e,he,(ih _ hdec e.val rfl).symm ▸ hm⟩

/-- All records can be recovered from the numbered parent and label maps
and the two endpoint arrays. -/
theorem Numbering.recover_nodes (hp : P.parent = Q.parent) (hl : P.loc = Q.loc)
    (hx : P.left = Q.left) (hy : P.right = Q.right) :
    T.nodes = S.nodes := by
  have hg := P.recover_groups Q hp hl
  have hn (k : Fin v) : P.node k = Q.node k := by
    have hd : (P.node k).direct = (Q.node k).direct := by
      ext a
      rw [← P.loc_iff, ← Q.loc_iff, hl]
    have hc : (P.node k).children = (Q.node k).children := by
      ext B
      simp only [P.children_iff, Q.children_iff, hp, hg]
    have hi : (P.node k).incoming = (Q.node k).incoming := by
      by_cases h : k.val = 0
      · rw [P.root_input k h, Q.root_input k h]
      · let e : EuclidTreeEdge v := ⟨k,Nat.pos_of_ne_zero h⟩
        change (P.node e.val).incoming = (Q.node e.val).incoming
        rw [P.input_eq, Q.input_eq]
        congr 1
        exact Prod.ext (congrFun hx e) (congrFun hy e)
    apply node_ext (hg k) hd hc hi
    intro B
    let e := (P.childEquiv k).symm B
    let f : {e : EuclidTreeEdge v // Q.parent e.val = k} :=
      ⟨e.val, hp ▸ e.property⟩
    have hB : P.childEquiv k e = B := (P.childEquiv k).apply_symm_apply B
    have hBg : (P.node e.val.val).group = B.val := congrArg Subtype.val hB
    have hQ : Q.childEquiv k f = ⟨B.val, hc ▸ B.property⟩ :=
      Subtype.ext ((hg e.val.val).symm.trans hBg)
    rw [← hQ, ← hB, P.site_eq, Q.site_eq]
    exact congrFun hx e.val
  ext w
  constructor
  · intro hw
    let k := P.enum.symm ⟨w,hw⟩
    have he : P.node k = w := congrArg Subtype.val (P.enum.apply_symm_apply _)
    rw [← he, hn]
    exact Q.mem k
  · intro hw
    let k := Q.enum.symm ⟨w,hw⟩
    have he : Q.node k = w := congrArg Subtype.val (Q.enum.apply_symm_apply _)
    rw [← he, ← hn]
    exact P.mem k

end

end SigmaModel.EuclidTreeExpansion
