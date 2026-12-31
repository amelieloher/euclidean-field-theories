module

public import SigmaModel.Proofs.Bg.Polymer.Tree.Edges

/-! Branch decomposition of finite trees for `TreeJoining` (L1703–1710, L2924–2930). -/

public section

noncomputable section

open scoped Classical

namespace SigmaModel.Bg.Polymer.Joining

open Finset SimpleGraph

/-- A finite rooted subtree, represented in its ambient graph. -/
structure Rooted {P : Type*} (G : SimpleGraph P) where
  root : P
  verts : Finset P
  graph : SimpleGraph P
  root_mem : root ∈ verts
  support_subset : graph.support ⊆ (verts : Set P)
  le : graph ≤ G
  tree : (graph.induce (verts : Set P)).IsTree

namespace Rooted

variable {P : Type*} {G : SimpleGraph P}

theorem ext_data {t u : Rooted G} (hr : t.root = u.root) (hv : t.verts = u.verts)
    (hg : t.graph = u.graph) : t = u := by
  cases t
  cases u
  simp_all

private theorem reach_induce {H : SimpleGraph P} {S : Set P} (hS : H.support ⊆ S)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) (h : H.Reachable x y) :
    (H.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Reachable.refl _
  | @tail u v _ huv ih =>
    exact (ih (hS huv.left_mem_support)).trans
      ((induce_adj.mpr huv : (H.induce S).Adj ⟨u, hS huv.left_mem_support⟩ ⟨v, hy⟩).reachable)

private theorem connected (t : Rooted G) {x y : P} (hx : x ∈ t.verts) (hy : y ∈ t.verts) :
    t.graph.Reachable x y :=
  (t.tree.connected ⟨x, hx⟩ ⟨y, hy⟩).map (SimpleGraph.Embedding.induce _).toHom

private theorem bridge (t : Rooted G) {x y : P} (hxy : t.graph.Adj x y) :
    t.graph.IsBridge s(x, y) := by
  have hx := t.support_subset hxy.left_mem_support
  have hy := t.support_subset hxy.right_mem_support
  let H := t.graph.deleteEdges {s(x, y)}
  have hsub : H.support ⊆ (t.verts : Set P) :=
    (support_mono (t.graph.deleteEdges_le _)).trans t.support_subset
  rw [isBridge_iff]
  intro h
  have h' := reach_induce hsub hx hy h
  have ha : (t.graph.induce (t.verts : Set P)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp t.tree.isAcyclic ha)
  refine h'.mono (fun u v huv => ?_)
  obtain ⟨huv, hne⟩ := deleteEdges_adj.mp huv
  refine deleteEdges_adj.mpr ⟨huv, fun he => hne ?_⟩
  rw [Set.mem_singleton_iff] at he ⊢
  rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩)

/-- The children of the root, indexed by their distinct root labels. -/
@[expose] def neighbors (t : Rooted G) : Finset P := t.verts.filter (t.graph.Adj t.root)

theorem mem_neighbors (t : Rooted G) (x : P) : x ∈ t.neighbors ↔ t.graph.Adj t.root x := by
  simp only [neighbors, mem_filter]
  exact ⟨And.right, fun h => ⟨t.support_subset h.right_mem_support, h⟩⟩

private def cut (t : Rooted G) : SimpleGraph P := t.graph.deleteIncidenceSet t.root

private theorem cut_support (t : Rooted G) : t.cut.support ⊆ (t.verts : Set P) :=
  (support_mono (t.graph.deleteIncidenceSet_le _)).trans t.support_subset

private theorem cut_reach_ne (t : Rooted G) {x y : P}
    (hx : x ≠ t.root) (h : t.cut.Reachable x y) : y ≠ t.root := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ h _ => exact (deleteIncidenceSet_adj.mp h).2.2

private theorem cut_reach_mem (t : Rooted G) {x y : P}
    (hx : x ∈ t.verts) (h : t.cut.Reachable x y) : y ∈ t.verts := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ h _ => exact t.cut_support h.right_mem_support

private theorem cut_le_delete_edge (t : Rooted G) (x : P) :
    t.cut ≤ t.graph.deleteEdges {s(t.root, x)} := by
  intro u v h
  obtain ⟨h, hu, hv⟩ := deleteIncidenceSet_adj.mp h
  refine deleteEdges_adj.mpr ⟨h, ?_⟩
  intro hm
  rcases Sym2.eq_iff.mp hm with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact hu rfl
  · exact hv rfl

private theorem distinct_neighbors_not_reachable (t : Rooted G) {x y : P}
    (hx : x ∈ t.neighbors) (hy : y ∈ t.neighbors) (hne : x ≠ y) :
    ¬ t.cut.Reachable x y := by
  intro h
  have hax := (t.mem_neighbors x).mp hx
  have hay := (t.mem_neighbors y).mp hy
  have ha : (t.graph.deleteEdges {s(t.root, x)}).Adj t.root y := by
    refine deleteEdges_adj.mpr ⟨hay, ?_⟩
    intro hm
    rcases Sym2.eq_iff.mp hm with ⟨_, he⟩ | ⟨_, he⟩
    · exact hne he.symm
    · exact hay.ne he.symm
  exact (isBridge_iff.mp (t.bridge hax))
    (ha.reachable.trans (h.symm.mono (t.cut_le_delete_edge x)))

private def branchVerts (t : Rooted G) (x : P) : Finset P :=
  t.verts.filter (t.cut.Reachable x)

private theorem mem_branchVerts (t : Rooted G) {x y : P} (hx : x ∈ t.verts) :
    y ∈ t.branchVerts x ↔ t.cut.Reachable x y := by
  simp only [branchVerts, mem_filter]
  exact ⟨And.right, fun h => ⟨t.cut_reach_mem hx h, h⟩⟩

private theorem branchVerts_subset (t : Rooted G) (x : P) : t.branchVerts x ⊆ t.verts :=
  filter_subset _ _

/-- The branch below a child, after deleting the edges incident to the root. -/
def branch (t : Rooted G) (x : t.neighbors) : Rooted G where
  root := x
  verts := t.branchVerts x
  graph := (t.cut.induce (t.branchVerts x : Set P)).spanningCoe
  root_mem := (t.mem_branchVerts ((mem_filter.mp x.2).1)).mpr (Reachable.refl _)
  support_subset := by
    rw [support_spanningCoe]
    rintro _ ⟨v, _, rfl⟩
    exact v.property
  le := (t.cut.spanningCoe_induce_le _).trans ((t.graph.deleteIncidenceSet_le _).trans t.le)
  tree := by
    rw [induce_spanningCoe]
    refine ⟨?_, ?_⟩
    · have hs : (t.branchVerts x : Set P) = (t.cut.connectedComponentMk x).supp := by
        ext y
        rw [Finset.mem_coe, t.mem_branchVerts (mem_filter.mp x.2).1,
          ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]
      rw [hs]
      exact (t.cut.connectedComponentMk x).connected_toSimpleGraph
    · have hsub : (t.branchVerts x : Set P) ⊆ (t.verts : Set P) :=
        t.branchVerts_subset x
      exact (t.tree.isAcyclic.embedding (t.graph.induceHomOfLE hsub)).anti
        (fun _ _ h => (t.graph.deleteIncidenceSet_le _) h)

theorem branch_le (t : Rooted G) (x : t.neighbors) : G.Adj t.root (t.branch x).root :=
  t.le ((t.mem_neighbors x).mp x.2)

theorem branch_card_lt (t : Rooted G) (x : t.neighbors) :
    (t.branch x).verts.card < t.verts.card := by
  have hx := (t.mem_neighbors x).mp x.2
  refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨t.branchVerts_subset x, ?_⟩)
  intro h
  have hr : t.root ∈ (t.branch x).verts := h.symm ▸ t.root_mem
  exact t.cut_reach_ne hx.ne.symm
    ((t.mem_branchVerts (t.support_subset hx.right_mem_support)).mp hr) rfl

/-- All the branches at the root, with each branch occurring once. -/
@[expose] def forest (t : Rooted G) : Finset (Rooted G) := t.neighbors.attach.image t.branch

theorem mem_forest (t : Rooted G) (b : Rooted G) : b ∈ t.forest ↔ ∃ x, t.branch x = b := by
  simp [forest]

private theorem branch_root_notMem (t : Rooted G) (x : t.neighbors) :
    t.root ∉ (t.branch x).verts := by
  have hx := (t.mem_neighbors x).mp x.2
  intro h
  exact t.cut_reach_ne hx.ne.symm ((t.mem_branchVerts (mem_filter.mp x.2).1).mp h) rfl

private theorem branch_verts_disjoint (t : Rooted G) {x y : t.neighbors} (h : x ≠ y) :
    Disjoint (t.branch x).verts (t.branch y).verts := by
  refine disjoint_left.mpr (fun v hx hy => t.distinct_neighbors_not_reachable x.2 y.2
    (fun hxy => h (Subtype.ext hxy)) ?_)
  exact ((t.mem_branchVerts (mem_filter.mp x.2).1).mp hx).trans
    ((t.mem_branchVerts (mem_filter.mp y.2).1).mp hy).symm

private theorem covered (t : Rooted G) {v : P} (h : t.graph.Reachable t.root v) :
    v = t.root ∨ ∃ x : t.neighbors, t.cut.Reachable x v := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl rfl
  | @tail u v _ huv ih =>
    by_cases hv : v = t.root
    · exact Or.inl hv
    · rcases ih with rfl | ⟨x, hx⟩
      · exact Or.inr ⟨⟨v, (t.mem_neighbors _).mpr huv⟩, Reachable.refl _⟩
      · have hu := t.cut_reach_ne (t.mem_neighbors x |>.mp x.2).ne.symm hx
        exact Or.inr ⟨x, hx.trans (deleteIncidenceSet_adj.mpr ⟨huv, hu, hv⟩).reachable⟩

theorem verts_forest (t : Rooted G) : t.verts = insert t.root (t.forest.biUnion verts) := by
  ext v
  rw [mem_insert, mem_biUnion]
  constructor
  · intro hv
    rcases t.covered (t.connected t.root_mem hv) with rfl | ⟨x, hx⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t.branch x, (t.mem_forest _).mpr ⟨x, rfl⟩,
        (t.mem_branchVerts (mem_filter.mp x.2).1).mpr hx⟩
  · rintro (rfl | ⟨b, hb, hv⟩)
    · exact t.root_mem
    · obtain ⟨x, rfl⟩ := (t.mem_forest b).mp hb
      exact t.branchVerts_subset x hv

private theorem adj_branch (t : Rooted G) (x : t.neighbors) {u v : P} :
    (t.branch x).graph.Adj u v ↔
      t.cut.Adj u v ∧ u ∈ (t.branch x).verts ∧ v ∈ (t.branch x).verts := by
  constructor
  · intro h
    obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
    exact ⟨hab, a.property, b.property⟩
  · rintro ⟨h, hu, hv⟩
    exact (map_adj _ _ _ _).mpr ⟨⟨u, hu⟩, ⟨v, hv⟩, h, rfl, rfl⟩

private theorem adj_forest (t : Rooted G) (u v : P) :
    t.graph.Adj u v ↔
      (u = t.root ∧ ∃ b ∈ t.forest, b.root = v) ∨
      (v = t.root ∧ ∃ b ∈ t.forest, b.root = u) ∨
      ∃ b ∈ t.forest, b.graph.Adj u v := by
  constructor
  · intro h
    by_cases hu : u = t.root
    · subst u
      let x : t.neighbors := ⟨v, (t.mem_neighbors _).mpr h⟩
      exact Or.inl ⟨rfl, t.branch x, (t.mem_forest _).mpr ⟨x, rfl⟩, rfl⟩
    by_cases hv : v = t.root
    · subst v
      let x : t.neighbors := ⟨u, (t.mem_neighbors _).mpr h.symm⟩
      exact Or.inr (Or.inl ⟨rfl, t.branch x, (t.mem_forest _).mpr ⟨x, rfl⟩, rfl⟩)
    obtain ⟨x, hx⟩ := (t.covered (t.connected t.root_mem
      (t.support_subset h.left_mem_support))).resolve_left hu
    have hc := deleteIncidenceSet_adj.mpr ⟨h, hu, hv⟩
    have hr (w : P) := t.mem_branchVerts (y := w) (mem_filter.mp x.2).1
    exact Or.inr (Or.inr ⟨t.branch x, (t.mem_forest _).mpr ⟨x, rfl⟩,
      (t.adj_branch x).mpr ⟨hc, (hr u).mpr hx, (hr v).mpr (hx.trans hc.reachable)⟩⟩)
  · rintro (⟨rfl, b, hb, rfl⟩ | ⟨rfl, b, hb, rfl⟩ | ⟨b, hb, h⟩)
    · obtain ⟨x, rfl⟩ := (t.mem_forest b).mp hb
      exact (t.mem_neighbors _).mp x.2
    · obtain ⟨x, rfl⟩ := (t.mem_forest b).mp hb
      exact ((t.mem_neighbors _).mp x.2).symm
    · obtain ⟨x, rfl⟩ := (t.mem_forest b).mp hb
      exact (deleteIncidenceSet_adj.mp ((t.adj_branch x).mp h).1).1

theorem eq_of_root_forest {t u : Rooted G} (hr : t.root = u.root) (hf : t.forest = u.forest) :
    t = u := by
  refine ext_data hr ?_ ?_
  · rw [t.verts_forest, u.verts_forest, hr, hf]
  · ext x y
    rw [t.adj_forest, u.adj_forest, hr, hf]

@[expose] def weight (κ : P → ℝ) (t : Rooted G) : ℝ := ∏ x ∈ t.verts, κ x

theorem weight_nonneg (κ : P → ℝ) (hκ : ∀ p, 0 ≤ κ p) (t : Rooted G) :
    0 ≤ t.weight κ := prod_nonneg (fun _ _ => hκ _)

theorem weight_forest (κ : P → ℝ) (t : Rooted G) :
    t.weight κ = κ t.root * ∏ b ∈ t.forest, b.weight κ := by
  unfold weight
  conv_lhs => rw [t.verts_forest]
  rw [prod_insert]
  · rw [prod_biUnion]
    intro a ha b hb hn
    obtain ⟨x, rfl⟩ := (t.mem_forest a).mp ha
    obtain ⟨y, rfl⟩ := (t.mem_forest b).mp hb
    exact t.branch_verts_disjoint (fun h => hn (congrArg t.branch h))
  · intro h
    obtain ⟨b, hb, hv⟩ := mem_biUnion.mp h
    obtain ⟨x, rfl⟩ := (t.mem_forest b).mp hb
    exact t.branch_root_notMem x hv

/-- A spanning tree on a finite induced set, rooted at a specified member. -/
def ofInduce (D : Finset P) (r : (D : Set P)) (H : SimpleGraph (D : Set P))
    (hle : H ≤ G.induce (D : Set P)) (ht : H.IsTree) : Rooted G where
  root := r
  verts := D
  graph := H.spanningCoe
  root_mem := r.property
  support_subset := by
    rw [support_spanningCoe]
    rintro _ ⟨v, _, rfl⟩
    exact v.property
  le := map_le_of_le_comap hle
  tree := by rwa [induce_spanningCoe]

theorem ofInduce_data (D : Finset P) (r : (D : Set P)) (H : SimpleGraph (D : Set P))
    (hle : H ≤ G.induce (D : Set P)) (ht : H.IsTree) :
    (ofInduce D r H hle ht).root = r ∧ (ofInduce D r H hle ht).verts = D ∧
      (ofInduce D r H hle ht).graph = H.spanningCoe := ⟨rfl, rfl, rfl⟩

end Rooted
end SigmaModel.Bg.Polymer.Joining
