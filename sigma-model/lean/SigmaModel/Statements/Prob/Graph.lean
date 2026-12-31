module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# b.tilt.graphcount
P2:L4754, L5565–5568, L5697–5709, L5763.
Finite degrees and connected sets on the actual finite graph.
-/

@[expose] public section

open Finset

namespace SigmaModel

/-- Greedy colouring at maximum degree d. -/
def ProbGraphColor.Stmt : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    (∀ v, G.degree v ≤ d) → G.Colorable (d + 1)

/-- A connected component containing a root admits connected subsets of each
smaller positive size, containing that root. P2:L5707. -/
def ProbConnectedSubset.Stmt : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (v : V) (a : ℕ),
    v ∈ S → (G.induce (S : Set V)).Connected → 1 ≤ a → a ≤ S.card →
      ∃ T : Finset V, T ⊆ S ∧ v ∈ T ∧ T.card = a ∧
        (G.induce (T : Set V)).Connected

end SigmaModel
