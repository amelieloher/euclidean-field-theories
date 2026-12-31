module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
Literal finite-support formulas for b.mayer-ursell, b.gas-resummation and b.tour-count.
The site type can be a torus or the plane lattice. Labels retain paths and assignments in
the applications. Their support map records precisely the sites used by the formulas here.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace SigmaModel.Bg.Polymer

/-- Intersection graph on labels with a given site support. -/
def overlapGraph {P B : Type*} (supp : P → Finset B) : SimpleGraph P :=
  SimpleGraph.fromRel (fun x y => ¬ Disjoint (supp x) (supp y))

/-- The union of all the supports in a finite selection. -/
def supportUnion {P B : Type*} (supp : P → Finset B) (D : Finset P) : Finset B :=
  D.biUnion supp

/-- Distinct labels in the selection have disjoint supports. -/
def pairwiseDisjoint {P B : Type*} (supp : P → Finset B) (D : Finset P) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint (supp x) (supp y)

/-- Connectivity of a nonempty selection in the graph induced by that selection. -/
def connected {P B : Type*} (supp : P → Finset B) (D : Finset P) : Prop :=
  ((overlapGraph supp).induce (D : Set P)).Connected

/-- The part of a selection reachable from a given member inside the selection. -/
def component {P B : Type*} (supp : P → Finset B) (D : Finset P) (x : P) : Finset P :=
  D.filter (fun y => ∃ (hx : x ∈ D) (hy : y ∈ D),
    ((overlapGraph supp).induce (D : Set P)).Reachable ⟨x, hx⟩ ⟨y, hy⟩)

/-- Weight at a site, zero on labels whose support misses it. -/
def siteWeight {P B : Type*} (supp : P → Finset B) (b : B) (w : P → ℝ) (p : P) : ℝ :=
  if b ∈ supp p then w p else 0

/-- Ordered nonempty tuples, indexed by length minus one. Positions may repeat labels. -/
abbrev Tuple (P : Type*) := Σ n : ℕ, Fin (n + 1) → P

/-- The support of a tuple, forgetting multiplicities. -/
def tupleSupport {P B : Type*} (supp : P → Finset B) (c : Tuple P) : Finset B :=
  Finset.univ.biUnion (fun i => supp (c.2 i))

/-- Incompatibility graph on positions. Two occurrences of one nonempty support overlap. -/
def tupleGraph {P B : Type*} (supp : P → Finset B) (c : Tuple P) :
    SimpleGraph (Fin (c.1 + 1)) :=
  overlapGraph (supp ∘ c.2)

/-- Ursell coefficient as the signed number of connected spanning edge subsets. -/
def ursell {V : Type*} [Fintype V] (G : SimpleGraph V) : ℤ :=
  ∑ E ∈ G.edgeFinset.powerset.filter (fun E =>
    ∀ x y, Relation.ReflTransGen (fun a b => s(a, b) ∈ E) x y),
    (-1 : ℤ) ^ E.card

/-- Divisor for the ordered expansion, indexed by length minus one. -/
def factorialWeight {P : Type*} (c : Tuple P) : ℝ :=
  ((c.1 + 1).factorial : ℝ)⁻¹

/-- Product of input multipliers, counting repeated labels with their multiplicities. -/
def tupleProduct {P : Type*} (w : P → ℝ) (c : Tuple P) : ℝ :=
  ∏ i, w (c.2 i)

/-- The Kotecký–Preiss test, with the full incompatible-neighbour sum defined at each label.
The compatibility relation also governs edges between repeated occurrences of a label. -/
structure KPCondition {P : Type*} (compatible : P → P → Prop) (κ a : P → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ κ p
  cost_nonneg : ∀ p, 0 ≤ a p
  summable : ∀ p, Summable (fun q => if compatible p q then 0 else κ q * Real.exp (a q))
  bound : ∀ p, (∑' q, if compatible p q then 0 else κ q * Real.exp (a q)) ≤ a p

/-- The Kotecký–Preiss test for intersection of supports. -/
abbrev KP {P B : Type*} (supp : P → Finset B) (κ a : P → ℝ) : Prop :=
  KPCondition (fun p q => Disjoint (supp p) (supp q)) κ a

/-- The coefficient of a tuple for a general complex amplitude. -/
def clusterWeight {P B : Type*} (supp : P → Finset B) (A : Tuple P → ℂ) (c : Tuple P) : ℂ :=
  (factorialWeight c : ℂ) * (ursell (tupleGraph supp c) : ℂ) * A c

/-- The contribution of a disjoint selection to the gas partition function. -/
def gasWeight {P B : Type*} (supp : P → Finset B) (z : P → ℂ) (D : Finset P) : ℂ :=
  if pairwiseDisjoint supp D then ∏ p ∈ D, z p else 0

end SigmaModel.Bg.Polymer
