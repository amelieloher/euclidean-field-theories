module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Powerset

/-!
b.gas-resummation. Finite regrouping of labels by key; see
the declarations below.
-/

@[expose] public section

open scoped BigOperators Classical

namespace SigmaModel.Bg

/-- b.gas-resummation, merging labels with identical keys for `d.obs.density` (L1082–1091),
`p.exp.product/identity` (L1483–1499), and the output cover in `p.exp.log/identity`
(L1714–1719). Take the key to record the support, assigned bonds and any data used in the
admissibility test. Then disjoint nonempty supports imply injectivity on a selection.
The predicate `good` checks disjointness and the partition of active bonds on the keys.
The equality holds for signed real weights and has no constants. -/
def CoverRegroup.Stmt : Prop :=
  ∀ {P K R : Type*} [Fintype P] [Fintype K] [DecidableEq K] [CommSemiring R]
      (key : P → K) (w : P → R) (good : Finset K → Prop),
    (∑ D ∈ (Finset.univ : Finset (Finset P)).filter (fun (D : Finset P) =>
        Set.InjOn key (D : Set P) ∧ good (Finset.image key D)),
      ∏ p ∈ D, w p) =
      ∑ F ∈ (Finset.univ : Finset (Finset K)).filter good,
        ∏ k ∈ F, ∑ p ∈ Finset.univ.filter (fun p => key p = k), w p

end SigmaModel.Bg
