module

public import Phi44.Statements.Foundations.Fnd.GPPS.InfiniteVolume
import Phi44.Proofs.Foundations.GPPS.Limit.Incident

/-! # Paths on the labelled graph and on lifts of lattice sets -/

open Set Relation

namespace Phi44.Proofs.GPPSCluster

open Phi44.GPPS Phi44.Proofs.GPPSLimit

public abbrev ClusterVertex := TangledVertex Site (ColouredPort Site)
public abbrev ClusterPair := TangledPair Site

public abbrev clusterGraph (q : ClusterPair) := tangledGraph Set.univ false q 0 0
public abbrev ClusterAdj (q : ClusterPair) := (clusterGraph q).adj

/-- The vertex labels over a set of lattice sites. -/
@[expose] public def siteLift (S : Set Site) : Set ClusterVertex :=
  {u | u.elim False fun v => v.1 ∈ S}

public theorem cluster_vertex_some {q : ClusterPair} {u : ClusterVertex}
    (hu : u ∈ (clusterGraph q).vertices) : ∃ x p, u = some (x, p) := by
  cases u with
  | none => exact (Bool.noConfusion (show false = true from hu))
  | some v => exact ⟨v.1, v.2, rfl⟩

public theorem cluster_adj_symm (q : ClusterPair) {u v : ClusterVertex} :
    ClusterAdj q u v → ClusterAdj q v u := by
  rintro ⟨hu, hv, h⟩
  exact ⟨hv, hu, h.symm⟩

public theorem cluster_adj_irrefl (q : ClusterPair) (u : ClusterVertex) :
    ¬ ClusterAdj q u u := by
  rintro ⟨_, _, h⟩
  exact h.ne rfl

/-- The two ways of joining visible vertices: a local tangling or a
matching pair of bond endpoints. -/
@[expose] public def portLink (q : ClusterPair) (x : Site) (p : ColouredPort Site)
    (y : Site) (r : ColouredPort Site) : Prop :=
  (x = y ∧ p ≠ r ∧ q.2 x p r = true) ∨
    ∃ (c : Bool) (i : ℕ), x ≠ y ∧ p = (c, .inl (some y, i)) ∧
      r = (c, .inl (some x, i)) ∧ i < (if c then q.1.2 else q.1.1) s(some x, some y)

public theorem cluster_adj_iff {q : ClusterPair} {x y : Site} {p r : ColouredPort Site} :
    ClusterAdj q (some (x, p)) (some (y, r)) ↔
      IsActivePort q x p ∧ IsActivePort q y r ∧
        (portLink q x p y r ∨ portLink q y r x p) := by
  have hn {a b : Site} {s t : ColouredPort Site} (h : portLink q a s b t) :
      some (a, s) ≠ some (b, t) := by
    intro he
    have := Prod.mk.inj (Option.some.inj he)
    rcases h with ⟨_, h, _⟩ | ⟨_, _, h, _⟩
    · exact h this.2
    · exact h this.1
  have hadj (hu : some (x, p) ∈ (clusterGraph q).vertices)
      (hv : some (y, r) ∈ (clusterGraph q).vertices) :
      (clusterGraph q).graph.Adj ⟨some (x, p), hu⟩ ⟨some (y, r), hv⟩ ↔
        some (x, p) ≠ some (y, r) ∧ (portLink q x p y r ∨ portLink q y r x p) := by
    change IsGraphVertex Set.univ false q 0 0 (some (x, p)) at hu
    change IsGraphVertex Set.univ false q 0 0 (some (y, r)) at hv
    have hne :
        ((⟨some (x, p), hu⟩ : {v | IsGraphVertex Set.univ false q 0 0 v}) ≠
          ⟨some (y, r), hv⟩) ↔ some (x, p) ≠ some (y, r) :=
      not_congr Subtype.ext_iff
    rcases p with ⟨c, (⟨(_ | z), i⟩ | i)⟩ <;>
      rcases r with ⟨d, (⟨(_ | t), j⟩ | j)⟩ <;>
      exact hne.and Iff.rfl
  constructor
  · rintro ⟨hu, hv, h⟩
    exact ⟨hu, hv, ((hadj hu hv).mp h).2⟩
  · rintro ⟨hu, hv, h⟩
    exact ⟨hu, hv, (hadj hu hv).mpr ⟨h.elim (fun h => hn h) (fun h => (hn h).symm), h⟩⟩

/-- Adjacency from a positive copy count, including both endpoint tests. -/
public theorem paired_adj {q : ClusterPair} {x y : Site} (hxy : x ≠ y)
    {c : Bool} {i : ℕ} (hi : i < (if c then q.1.2 else q.1.1) s(some x, some y)) :
    ClusterAdj q (some (x, (c, .inl (some y, i)))) (some (y, (c, .inl (some x, i)))) := by
  apply cluster_adj_iff.mpr
  refine ⟨⟨trivial, trivial, fun h => hxy (Option.some.inj h).symm, hi⟩,
    ⟨trivial, trivial, fun h => hxy (Option.some.inj h), ?_⟩,
    Or.inl (Or.inr ⟨c, i, hxy, rfl, rfl, hi⟩)⟩
  rwa [Sym2.eq_swap]

public theorem connectedIn_refl {W : Set ClusterVertex} {q : ClusterPair} {u : ClusterVertex}
    (hu : u ∈ (clusterGraph q).vertices) (hw : u ∈ W) :
    CurrentConnectedIn W q u u :=
  ⟨hu, hu, hw, hw, .refl⟩

public theorem connectedIn_of_adj {W : Set ClusterVertex} {q : ClusterPair} {u v : ClusterVertex}
    (h : ClusterAdj q u v) (hu : u ∈ W) (hv : v ∈ W) :
    CurrentConnectedIn W q u v := by
  obtain ⟨hu', hv', e⟩ := h
  exact ⟨hu', hv', hu, hv, .single ⟨hu, hv, hu', hv', e⟩⟩

public theorem connectedIn_symm {W : Set ClusterVertex} {q : ClusterPair} {u v : ClusterVertex}
    (h : CurrentConnectedIn W q u v) : CurrentConnectedIn W q v u := by
  have _ : Std.Symm (fun a b => a ∈ W ∧ b ∈ W ∧ ClusterAdj q a b) :=
    ⟨fun _ _ h => ⟨h.2.1, h.1, cluster_adj_symm q h.2.2⟩⟩
  exact ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, symm h.2.2.2.2⟩

public theorem connectedIn_trans {W : Set ClusterVertex} {q : ClusterPair} {u v w : ClusterVertex}
    (h : CurrentConnectedIn W q u v) (h' : CurrentConnectedIn W q v w) :
    CurrentConnectedIn W q u w :=
  ⟨h.1, h'.2.1, h.2.2.1, h'.2.2.2.1, h.2.2.2.2.trans h'.2.2.2.2⟩

public theorem connectedIn_mono {W Z : Set ClusterVertex} {q : ClusterPair} {u v : ClusterVertex}
    (h : CurrentConnectedIn W q u v) (hW : W ⊆ Z) :
    CurrentConnectedIn Z q u v :=
  ⟨h.1, h.2.1, hW h.2.2.1, hW h.2.2.2.1,
    ReflTransGen.mono (fun _ _ h => ⟨hW h.1, hW h.2.1, h.2.2⟩) _ _ h.2.2.2.2⟩

public theorem connected_of_connectedIn {W : Set ClusterVertex} {q : ClusterPair}
    {u v : ClusterVertex} (h : CurrentConnectedIn W q u v) : CurrentConnected q u v :=
  connectedIn_mono h (Set.subset_univ _)

public theorem connectedIn_map {W Z : Set ClusterVertex} {q w : ClusterPair}
    (f : ClusterVertex → ClusterVertex)
    (hW : ∀ u ∈ W, f u ∈ Z)
    (hV : ∀ u ∈ W, u ∈ (clusterGraph q).vertices → f u ∈ (clusterGraph w).vertices)
    (hAdj : ∀ u v, u ∈ W → v ∈ W → ClusterAdj q u v → CurrentConnectedIn Z w (f u) (f v))
    {u v : ClusterVertex} (h : CurrentConnectedIn W q u v) :
    CurrentConnectedIn Z w (f u) (f v) :=
  ⟨hV u h.2.2.1 h.1, hV v h.2.2.2.1 h.2.1, hW u h.2.2.1, hW v h.2.2.2.1,
    ReflTransGen.lift' f (fun a b h' => (hAdj a b h'.1 h'.2.1 h'.2.2).2.2.2.2) u v h.2.2.2.2⟩

/-- Infinitude of the component in the graph induced by W. -/
@[expose] public def infiniteIn (W : Set ClusterVertex) (q : ClusterPair) (u : ClusterVertex) : Prop :=
  Set.Infinite {v | CurrentConnectedIn W q u v}

public theorem infiniteIn_connected {W : Set ClusterVertex} {q : ClusterPair} {u : ClusterVertex}
    (h : infiniteIn W q u) : CurrentConnectedIn W q u u := by
  obtain ⟨v, hv⟩ := h.nonempty
  exact connectedIn_refl hv.1 hv.2.2.1

public theorem infiniteIn_mono {W Z : Set ClusterVertex} {q : ClusterPair} {u : ClusterVertex}
    (h : infiniteIn W q u) (hW : W ⊆ Z) : infiniteIn Z q u :=
  h.mono fun _ hv => connectedIn_mono hv hW

end Phi44.Proofs.GPPSCluster
