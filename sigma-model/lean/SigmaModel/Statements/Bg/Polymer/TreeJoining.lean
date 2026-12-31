module

public import SigmaModel.Statements.Bg.Polymer.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
b.mayer-ursell. Connected graph grouping (L1712, L2906–2909), the greedy spanning-tree
bound (L1712, L2910–2912) and the rooted-tree majorant (L1703–1710, L2919–2930).
-/

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace SigmaModel.Bg

open Polymer

namespace Polymer

/-- The number of spanning trees, including the single edgeless tree on one vertex. -/
def spanningTreeCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (G.edgeFinset.powerset.filter (fun E : Finset (Sym2 V) =>
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).IsTree)).card

end Polymer

/-- b.mayer-ursell, connected graph grouping in `p.exp.log/identity` (L1712) and
`u.s89.partition` (L2906–2909). Take the overlap graph of positions or the graph of
overlaps between the incidence components on L2904. Its nonedges have no effect, and
each edge has a hard-core factor zero. The sum groups selected edges by the partition of
their vertex set into connected components. There are no constants. -/
def UrsellGraphExpansion.Stmt : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
    (if G.edgeFinset.Nonempty then 0 else 1 : ℤ) =
      ∑ π ∈ (Finset.univ : Finset (Finset (Finset V))).filter (fun π =>
        (∀ D ∈ π, D.Nonempty) ∧ pairwiseDisjoint id π ∧ π.biUnion id = Finset.univ),
        ∏ D ∈ π, ursell (G.induce (D : Set V))

/-- b.mayer-ursell, pointwise tree bound in `p.exp.log/identity` (L1712) and
`u.s89.partition` (L2910–2912). Use each nonempty graph of overlap components at fixed
labels and incidences. For a fixed edge order, the signed sum in each greedy spanning-tree
class has modulus at most one. The bound depends only on the graph. -/
def UrsellTree.Stmt : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V),
    (ursell G).natAbs ≤ spanningTreeCount G

/-- b.mayer-ursell, `u.s45.joining`, `p.exp.log/bounds`, `p.exp.log/changes`
(L1703–1710, L1721–1738, L1743–1748), and the factor-two tail test in `p.count.rotation`
(L7064). There the incompatible pairs are intersecting supports, `focus` means meeting a
fixed site, and `a` is the input load. L1053 and the weighted site norm give the KP test.
On the plane, L1555–1559 and L1729–1738 bound finite subsums of the focused input.

For `e.loc.tree` (L2919–2930), use the disjoint sum of labels and regions; incompatible
pairs are allowed tree edges (label overlaps and label–region incidences). Root at one region
by taking `focus` to be equality to its label in that sum type. L2916 and L2928 supply the KP
test with costs equal to label load and region size. The focused input sum is one weighted
region term. These bounds have constant one. Any input multipliers can be included in `κ`,
with one copy per tuple position. -/
def TreeJoining.Stmt : Prop :=
  ∀ {P : Type*} (compatible : P → P → Prop) (κ a : P → ℝ),
    (∀ p q, compatible p q ↔ compatible q p) → KPCondition compatible κ a →
    ∀ focus : P → Prop,
    let input := fun p => if focus p then κ p * Real.exp (a p) else 0
    let adj := fun p q => ¬ compatible p q
    let tuples := fun c : Tuple P =>
      if ∃ i, focus (c.2 i) then
        factorialWeight c * spanningTreeCount (SimpleGraph.fromRel (fun i j => adj (c.2 i) (c.2 j)))
          * tupleProduct κ c
      else 0
    let sets := fun D : Finset P =>
      if ∃ p ∈ D, focus p then
        (spanningTreeCount ((SimpleGraph.fromRel adj).induce (D : Set P)) : ℝ) * ∏ p ∈ D, κ p
      else 0
    Summable input →
      (Summable tuples ∧ (∑' c, tuples c) ≤ ∑' p, input p) ∧
      (Summable sets ∧ (∑' D, sets D) ≤ ∑' p, input p)

end SigmaModel.Bg
