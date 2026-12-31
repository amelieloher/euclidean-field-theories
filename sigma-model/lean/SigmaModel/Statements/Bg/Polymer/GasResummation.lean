module

public import SigmaModel.Statements.Bg.Polymer.Basic
public import Mathlib.Data.Finset.Sum

/-!
b.gas-resummation. Port from balaban-lean (Apache-2.0, repository file LICENSE).
See Balaban/Polymer/Decomposition.lean, `decomposition`, and
Balaban/Polymer/Gas.lean, `actGasXi_eq` and `coreAct_local`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace SigmaModel.Bg

open Polymer

namespace Polymer

/-- The connected components of a finite label selection, listed by their member sets. -/
def components {P B : Type*} (supp : P → Finset B) (D : Finset P) : Finset (Finset P) :=
  D.image (component supp D)

end Polymer

/-- b.gas-resummation, splitting a selection into its connected components
(`p.exp.product/identity` and `p.exp.product/local`, L1471–1499, L1521, L1680).
`valid` encodes the local selection tests. The support construction and locality of the
tests and integrands in L1471–1487 give the two component hypotheses. Apply on finite
label lists first, using L1499 and L1555–1559 to pass absolute sums to the limit.
The global test
`good` can ask that the assigned marks partition the active set. The right side applies
it to the union of the selections, so a global partition test needs no locality
hypothesis. There are no constants. -/
def ConnectedSelections.Stmt : Prop :=
  ∀ {P B R : Type*} [Fintype P] [CommSemiring R] (supp : P → Finset B)
      (valid good : Finset P → Prop) (w : Finset P → R),
    (∀ p, (supp p).Nonempty) →
    (∀ D, valid D ↔ ∀ C ∈ components supp D, valid C) →
    (∀ D, valid D → w D = ∏ C ∈ components supp D, w C) →
    (∑ D ∈ (Finset.univ : Finset (Finset P)).filter (fun D => valid D ∧ good D), w D) =
      ∑ F ∈ (Finset.univ : Finset (Finset (Finset P))).filter (fun F =>
        pairwiseDisjoint (supportUnion supp) F ∧
        (∀ C ∈ F, connected supp C ∧ valid C) ∧ good (F.biUnion id)),
        ∏ C ∈ F, w C

/-- b.gas-resummation, adjoining activated corrections to a marked cover in
`p.exp.log/identity` and `p.exp.log/changes` (L1714–1719, L1743–1748, L7028).
Here `H` labels original marked objects and `L` labels corrections. For the restricted
logarithm, `link` is intersection of supports. For mask changes, use a shared active bond
or intersection, with zero correction weight where the change vanishes. L1088 and L1719
supply nonempty marked supports, and the support includes both sites of an assigned bond.
The global test `good` (for example that assignments partition the active bonds) is applied
to exactly the original marked labels on each side. Each connected output has such a label.

Use `r l = exp (D l) - 1`, with either real or complex scalars, to obtain the exponential
version. On a torus, correction exponents can first be summed by support and activation
key using their absolute bounds (L1739, L1748). Taking `link` to be support intersection
makes the support itself the activation key. The identity is algebraic and has no constants. -/
def GasResummation.Stmt : Prop :=
  ∀ {L H B R : Type*} [Fintype L] [Fintype H] [CommSemiring R]
      (cs : L → Finset B) (hs : H → Finset B) (link : L → H → Prop)
      (good : Finset H → Prop) (r : L → R) (τ : H → R),
    (∀ h, (hs h).Nonempty) → (∀ l h, link l h → ¬ Disjoint (cs l) (hs h)) →
    let supp := Sum.elim cs hs
    let valid : Finset (L ⊕ H) → Prop := fun C =>
      pairwiseDisjoint hs C.toRight ∧ ∀ l ∈ C.toLeft, ∃ h ∈ C.toRight, link l h
    (∑ D ∈ (Finset.univ : Finset (Finset H)).filter (fun D =>
        pairwiseDisjoint hs D ∧ good D),
      (∏ h ∈ D, τ h) * ∏ l ∈ Finset.univ.filter (fun l => ∃ h ∈ D, link l h), (1 + r l)) =
      ∑ F ∈ (Finset.univ : Finset (Finset (Finset (L ⊕ H)))).filter (fun F =>
        pairwiseDisjoint (supportUnion supp) F ∧
        (∀ C ∈ F, connected supp C ∧ valid C) ∧ good (F.biUnion Finset.toRight)),
        ∏ C ∈ F, ∏ p ∈ C, Sum.elim r τ p

end SigmaModel.Bg
