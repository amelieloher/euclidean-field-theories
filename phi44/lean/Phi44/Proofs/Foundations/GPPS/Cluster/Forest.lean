module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # The finite forest count for coarse trifurcation boxes

The terminals represent outlets of a finite volume, and deleting a
trifurcation vertex separates three terminals in its component.
-/

open Set Relation SimpleGraph
open scoped Classical

namespace Phi44.Proofs.GPPSCluster

/-- Adjacency with one vertex removed, viewed on the original labels. -/
@[expose] public def avoidsVertex {V : Type} (G : SimpleGraph V) (x : V) (u v : V) : Prop :=
  u ≠ x ∧ v ≠ x ∧ G.Adj u v

private theorem walk_avoiding {V : Type} {G H : SimpleGraph V} (hHG : H ≤ G)
    {x u v : V} (p : H.Walk u v) (h : x ∉ p.support) :
    ReflTransGen (avoidsVertex G x) u v := by
  induction p with
  | nil => exact .refl
  | @cons u w v e p ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at h
    exact .head ⟨Ne.symm h.1, fun he => h.2 (he.symm ▸ p.start_mem_support), hHG e⟩ (ih h.2)

private theorem avoiding_symm {V : Type} {G : SimpleGraph V} {x u v : V}
    (h : ReflTransGen (avoidsVertex G x) u v) : ReflTransGen (avoidsVertex G x) v u := by
  have _ : Std.Symm (avoidsVertex G x) :=
    ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  exact symm h

private theorem path_avoids_leaf {V : Type} {G : SimpleGraph V} {x u v : V}
    (hx : ∃! y, G.Adj x y) (hu : u ≠ x) (hv : v ≠ x)
    {p : G.Walk u v} (hp : p.IsPath) : x ∉ p.support := by
  obtain ⟨y, _, hy⟩ := hx
  induction p with
  | nil => simpa only [Walk.support_nil, List.mem_singleton] using hu.symm
  | @cons u w v e p ih =>
    obtain ⟨hp', hu'⟩ := (Walk.cons_isPath_iff e p).mp hp
    rw [Walk.support_cons, List.mem_cons, not_or]
    refine ⟨hu.symm, ih ?_ hv hp'⟩
    intro he
    subst w
    cases p with
    | nil => exact hv rfl
    | cons h t =>
      have heq := (hy _ e.symm).trans (hy _ h).symm
      exact hu' (by simp [heq])

private theorem acyclic_edges_le_support {V : Type} [Fintype V] {G : SimpleGraph V}
    (h : G.IsAcyclic) : G.edgeFinset.card ≤ G.support.toFinset.card := by
  classical
  by_cases hn : Nonempty G.support
  · have := hn
    obtain ⟨T, hle, _, ht⟩ := (connected_top (V := G.support)).exists_isTree_le_of_le_of_isAcyclic
      (H := G.induce G.support) le_top (h.induce _)
    have hcard := Finset.card_le_card ((edgeFinset_mono hle) :
      (G.induce G.support).edgeFinset ⊆ T.edgeFinset)
    rw [card_edgeFinset_induce_support] at hcard
    have hc := ht.card_edgeFinset
    rw [Set.toFinset_card]
    omega
  · have hG : G = ⊥ := by
      ext u v
      exact iff_of_false (fun h => hn ⟨u, v, h⟩) (by simp)
    simp [hG]

private theorem reachable_center {V : Type} {G H : SimpleGraph V} (hHG : H ≤ G)
    {x u v : V} (hr : H.Reachable u v)
    (hs : ¬ ReflTransGen (avoidsVertex G x) u v) :
    H.Reachable x u ∧ H.Reachable x v := by
  obtain ⟨p⟩ := hr
  have hx : x ∈ p.support := by
    by_contra hn
    exact hs (walk_avoiding hHG p hn)
  exact ⟨(p.takeUntil x hx).reachable.symm, (p.dropUntil x hx).reachable⟩

private theorem degree_at_split {V : Type} [Fintype V] {G H : SimpleGraph V}
    (hHG : H ≤ G) {x : V} {b : Fin 3 → V} (hbx : ∀ i, b i ≠ x)
    (hReach : ∀ i j, H.Reachable (b i) (b j))
    (hSep : Pairwise fun i j => ¬ ReflTransGen (avoidsVertex G x) (b i) (b j)) :
    3 ≤ H.degree x := by
  classical
  have hr (i : Fin 3) : H.Reachable x (b i) := by
    by_cases hi : i = 0
    · subst i
      exact (reachable_center hHG (hReach 0 1) (hSep (by decide : (0 : Fin 3) ≠ 1))).1
    · exact (reachable_center hHG (hReach 0 i) (hSep (Ne.symm hi))).2
  have hfirst (i : Fin 3) : ∃ y : H.neighborSet x,
      ReflTransGen (avoidsVertex G x) y.val (b i) := by
    obtain ⟨p, hp⟩ := (hr i).exists_isPath
    cases p with
    | nil => exact (hbx i rfl).elim
    | cons e p => exact ⟨⟨_, e⟩, walk_avoiding hHG p ((Walk.cons_isPath_iff e p).mp hp).2⟩
  choose f hf using hfirst
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    exact hSep hn ((avoiding_symm (hf i)).trans ((congrArg Subtype.val he).symm ▸ hf j))
  have hcard := Fintype.card_le_of_injective f hi
  simpa only [Fintype.card_fin, H.card_neighborSet_eq_degree] using hcard

/-- There are at most as many separated triples as terminals. Pruning a
minimal spanning forest for the terminals leaves every marked separator
with degree at least three, and every leaf in the terminal set. -/
public theorem trifurcation_card_le {V : Type} [Fintype V] (G : SimpleGraph V)
    (T B : Finset V)
    (hT : ∀ x ∈ T, ∃ b : Fin 3 → V,
      (∀ i, b i ∈ B ∧ b i ≠ x ∧ G.Reachable x (b i)) ∧
        Pairwise fun i j => ¬ ReflTransGen (avoidsVertex G x) (b i) (b j)) :
    T.card ≤ B.card := by
  classical
  let keeps (H : SimpleGraph V) := ∀ u ∈ B, ∀ v ∈ B, G.Reachable u v → H.Reachable u v
  obtain ⟨H, hHG, hmin⟩ := exists_minimal_le_of_wellFoundedLT keeps G (fun _ _ _ _ h => h)
  have hac : H.IsAcyclic := by
    obtain ⟨F, hFH, hFA, hR⟩ := H.exists_isAcyclic_reachable_eq_le
    exact hFA.anti (hmin.2 (by simpa only [keeps, hR] using hmin.1) hFH)
  have hleaf (x : V) (hdeg : H.degree x = 1) : x ∈ B := by
    by_contra hx
    have hu := degree_eq_one_iff_existsUnique_adj.mp hdeg
    obtain ⟨y, hy, _⟩ := hu
    have hu₂ := degree_eq_one_iff_existsUnique_adj.mp hdeg
    let J := H.deleteEdges {s(x, y)}
    have hJ : J ≤ H := deleteEdges_le _
    have hk : keeps J := by
      intro u hu' v hv' hr
      obtain ⟨p, hp⟩ := (hmin.1 u hu' v hv' hr).exists_isPath
      have ha := path_avoids_leaf hu₂ (fun h => hx (h ▸ hu')) (fun h => hx (h ▸ hv')) hp
      exact (p.toDeleteEdges _ (by
        intro e he he'
        obtain rfl := mem_singleton_iff.mp he'
        exact ha (p.fst_mem_support_of_mem_edges he))).reachable
    have hHJ := hmin.2 hk hJ
    exact (deleteEdges_adj.mp (hHJ hy)).2 (mem_singleton _)
  have hbranch (x : V) (hx : x ∈ T) : 3 ≤ H.degree x := by
    obtain ⟨b, hb, hs⟩ := hT x hx
    exact degree_at_split hHG (fun i => (hb i).2.1) (fun i j =>
      hmin.1 _ (hb i).1 _ (hb j).1 ((hb i).2.2.symm.trans (hb j).2.2)) hs
  have hsum : ∑ x ∈ H.support.toFinset,
      (2 + if x ∈ T then 1 else 0) ≤
        ∑ x ∈ H.support.toFinset, (H.degree x + if x ∈ B then 1 else 0) := by
    apply Finset.sum_le_sum
    intro x hx
    have hp : 0 < H.degree x :=
      (H.degree_pos_iff_mem_support _).mpr (Set.mem_toFinset.mp hx)
    by_cases ht : x ∈ T
    · have h := hbranch x ht
      simp only [ht, ite_true]
      omega
    · simp only [ht, ite_false, add_zero]
      by_cases he : H.degree x = 1
      · simp [he, hleaf x he]
      · omega
  have hsub : T ⊆ H.support.toFinset := fun x hx =>
    Set.mem_toFinset.mpr ((H.degree_pos_iff_mem_support _).mp (by have := hbranch x hx; omega))
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub, mul_comm _ 2,
    sum_degrees_support_eq_twice_card_edges, Nat.cast_id] at hsum
  have hc := acyclic_edges_le_support hac
  have hb : (H.support.toFinset ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  omega

end Phi44.Proofs.GPPSCluster
