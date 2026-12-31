module

public import SigmaModel.Statements.Bg.Polymer.TreeJoining
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Edge-set lemmas for `UrsellGraphExpansion` and `UrsellTree` (L1712, L2906–2912). -/

public section

noncomputable section

open scoped Classical

namespace SigmaModel.Bg.Polymer.TreeEdges

open Finset SimpleGraph

variable {V : Type*} [Fintype V]

/-- The graph spanned by the chosen edges on the ambient vertex type. -/
@[expose] def graph (E : Finset (Sym2 V)) : SimpleGraph V := fromEdgeSet (E : Set (Sym2 V))

theorem graph_adj {G : SimpleGraph V} {E : Finset (Sym2 V)} (hE : E ⊆ G.edgeFinset)
    {x y : V} : (graph E).Adj x y ↔ s(x, y) ∈ E := by
  refine (fromEdgeSet_adj _).trans ⟨And.left, fun h => ⟨h, ?_⟩⟩
  exact (G.mem_edgeFinset.mp (hE h)).ne

theorem reachable_iff {G : SimpleGraph V} {E : Finset (Sym2 V)}
    (hE : E ⊆ G.edgeFinset) (x y : V) :
    (graph E).Reachable x y ↔ Relation.ReflTransGen (fun a b => s(a, b) ∈ E) x y := by
  rw [reachable_iff_reflTransGen]
  exact ⟨fun h => h.mono (fun _ _ => (graph_adj hE).mp) _ _,
    fun h => h.mono (fun _ _ => (graph_adj hE).mpr) _ _⟩

theorem edgeFinset_graph {G : SimpleGraph V} {E : Finset (Sym2 V)}
    (hE : E ⊆ G.edgeFinset) : (graph E).edgeFinset = E := by
  ext e
  induction e using Sym2.ind with
  | _ x y => exact mem_edgeFinset.trans (graph_adj hE)

omit [Fintype V] in
theorem graph_mono {E F : Finset (Sym2 V)} (h : E ⊆ F) : graph E ≤ graph F :=
  fromEdgeSet_mono h

omit [Fintype V] in
theorem graph_insert (e : Sym2 V) (E : Finset (Sym2 V)) :
    graph (insert e E) = fromEdgeSet {e} ⊔ graph E := by
  ext x y
  simp only [graph, fromEdgeSet_adj, sup_adj, coe_insert, Set.mem_insert_iff,
    Set.mem_singleton_iff, mem_coe]
  exact or_and_right

omit [Fintype V] in
theorem graph_empty : graph (∅ : Finset (Sym2 V)) = ⊥ := by
  ext x y
  simp [graph]

theorem alternating_powerset {ι : Type*} (S : Finset ι) :
    (∑ E ∈ S.powerset, (-1 : ℤ) ^ E.card) = if S.Nonempty then 0 else 1 := by
  simp_rw [← Finset.prod_const]
  rw [← Finset.prod_one_add]
  by_cases h : S.Nonempty
  · simp [h, h.card_ne_zero]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end SigmaModel.Bg.Polymer.TreeEdges
