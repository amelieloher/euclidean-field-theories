module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
b.tour-count. Port from balaban-lean (Apache-2.0, repository file LICENSE),
Balaban/Polymer/Animals.lean, `exists_walk_of_connected`, `card_animals_le` and
`card_walkSupports_le`.
-/

@[expose] public section

open scoped Classical

namespace SigmaModel.Bg

/-- b.tour-count, tour used by `u.s45.loads` (L1053), `l.exp.weights` (L1578, L1675),
`x.s89.regions` (L2878–2880), `u.s89.partition` (L2914), and `u.s89.sparse` (L2990).
Use the graph of touching or nearby balls, or the site graph for the sparsity estimate.
The edges of the tour are edges of the given finite connected family.
A closed tour of length twice the number of tree edges visits exactly the selected labels.
The length depends only on the family's cardinality. -/
def SupportTour.Stmt : Prop :=
  ∀ {V : Type*} (G : SimpleGraph V) (D : Finset V) (x : V),
    x ∈ D → (G.induce (D : Set V)).Connected →
    ∃ p : G.Walk x x, p.length = 2 * (D.card - 1) ∧ p.support.toFinset = D

/-- b.tour-count, rooted-family count for `u.s45.initial` (L1096–1098) and
`l.exp.weights` (L1578–1580). Take the degree bound `Δ` from the allowed neighbours
of a typed mark, and `R` from the possible first marks meeting the given site.
For `u.s89.sparse` (L2992), take the bounded-degree box graph and the singleton
consisting of the box of the prescribed site.
The bound depends only on `Δ`, the size of `R`, and the number `j` of labels. -/
def TourCount.Stmt : Prop :=
  ∀ {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (Δ : ℕ),
    (∀ x, G.degree x ≤ Δ) → ∀ (R : Finset V) (j : ℕ),
    ∃ A : Finset (Finset V),
      (∀ D, D ∈ A ↔ D.card = j ∧ ¬ Disjoint D R ∧ (G.induce (D : Set V)).Connected) ∧
      A.card ≤ R.card * Δ ^ (2 * (j - 1))

/-- b.tour-count, chain count in `t.scr.decay` (L6175–6189). Use the graph of overlapping unit
balls and the possible centres of the first ball as `R`. Every simple chain with `m + 1`
centres is among the walks counted here. The bound depends only on `R.card`, the maximal
degree bound `Δ`, and the number `m` of steps. The walk-support recursion in
`Balaban/Polymer/Animals.lean` gives the proof with lists retained in order. -/
def ChainCount.Stmt : Prop :=
  ∀ {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (Δ : ℕ),
    (∀ x, G.degree x ≤ Δ) → ∀ (R : Finset V) (m : ℕ),
    ∃ A : Finset (List V),
      (∀ w, w ∈ A ↔ ∃ x ∈ R, ∃ y, ∃ p : G.Walk x y, p.length = m ∧ p.support = w) ∧
      A.card ≤ R.card * Δ ^ m

end SigmaModel.Bg
