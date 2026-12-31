module

public import SigmaModel.Statements.Bg.Polymer.Basic

/-!
b.mayer-ursell. The finite proof ports from balaban-lean, Balaban/Polymer/PE.lean
(`pe_xi_eq_exp`, `pe_clusterBound`), with the unsigned local estimate from
Balaban/Polymer/Local.lean (`pe_PY_bound`, `pe_PYGen_bound`).
Repository licence is Apache-2.0, file LICENSE.
-/

@[expose] public section

open scoped BigOperators Classical

namespace SigmaModel.Bg

open Polymer

/-- b.mayer-ursell, `e.exp.mayer` and `p.exp.log/identity` (L1680–1684, L1712–1717, L1739).
The activity `z` is signed real via the inclusion into ℂ. The complex form also serves
`l.count.contract` (L6974–6988). Use the connected background selections for `P` and the same
labels with activities set to zero when their supports meet the fixed marked union for the
restricted gas (L1714). L1703–1710 and L1721–1738 supply the majorant `κ` and the cost `a`
from the weighted site estimates and the support-size bound L1053.

For infinitely many labels on a finite torus, summing the site majorants over the finitely
many sites gives `Summable (fun p => κ p * Real.exp (a p))` since supports are nonempty.
At finite volume the complex exponential identity extends by finite truncations using the
two asserted absolute summabilities. There are no additional constants. -/
def MayerUrsell.Stmt : Prop :=
  ∀ {P B : Type*} (supp : P → Finset B) (κ a : P → ℝ) (z : P → ℂ),
    (∀ p, (supp p).Nonempty) → KP supp κ a →
    (∀ p, ‖z p‖ ≤ κ p) → Summable (fun p => κ p * Real.exp (a p)) →
    let gas := gasWeight supp z
    let W := clusterWeight supp (fun c => ∏ i, z (c.2 i))
    Summable (fun D => ‖gas D‖) ∧ Summable (fun c => ‖W c‖) ∧
      (∑' D, gas D) = Complex.exp (∑' c, W c)

/-- b.mayer-ursell, the absolute bound before grouping by support in `u.s45.joining` and
`p.exp.log/bounds` (L1703–1710, L1721–1738). At L6978–6988, L7028 and L7064, use the
new multipliers in the same tuple product. The majorant `κ` includes exponential load
slack, the multipliers and any per-entry factors used to absorb derivative losses.
The finite absolute subsums in L1555–1559 and L1729–1738 give the plane summability by
`summable_of_sum_le`. For `g` use the output exponent times the assigned load of the union.
Sum the site bounds over the sites of one label and use L1053 to obtain the KP test.
The absolute sum also bounds grouped local terms and any sublist. There are no fixed constants. -/
def MayerLocal.Stmt : Prop :=
  ∀ {P B : Type*} (supp : P → Finset B) (κ a m : P → ℝ) (g : Finset B → ℝ)
      (A : Tuple P → ℂ),
    (∀ p, (supp p).Nonempty) → KP supp κ a → (∀ p, 1 ≤ m p) → (∀ Y, 0 ≤ g Y) →
    (∀ c, (tupleGraph supp c).Connected →
      ‖A c‖ * Real.exp (g (tupleSupport supp c)) * tupleProduct m c ≤ tupleProduct κ c) →
    ∀ b : B,
      let input := siteWeight supp b (fun p => κ p * Real.exp (a p))
      let output := siteWeight (tupleSupport supp) b (fun c =>
        ‖clusterWeight supp A c‖ * Real.exp (g (tupleSupport supp c)) * tupleProduct m c)
      Summable input → Summable output ∧ (∑' c, output c) ≤ ∑' p, input p

end SigmaModel.Bg
