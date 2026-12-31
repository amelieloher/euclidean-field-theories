module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Crossing edges of a graph cut

The walk argument used to grow a connected set in `ProbConnectedSubset.Stmt`
(P2:L5707).
-/

public section

namespace SigmaModel.ProbGraph

/-- A walk from inside a set to outside it has an edge crossing the boundary. -/
theorem exists_adj_crossing {V : Type*} {G : SimpleGraph V} {s : Set V}
    {x y : V} (h : G.Reachable x y) (hx : x ∈ s) (hy : y ∉ s) :
    ∃ u ∈ s, ∃ v ∉ s, G.Adj u v := by
  classical
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b c hab p ih =>
    by_cases hb : b ∈ s
    · exact ih hb hy
    · exact ⟨a, hx, b, hb, hab⟩

end SigmaModel.ProbGraph
