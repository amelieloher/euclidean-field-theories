module

public import Phi44Eps.Defs.Core.Ferromagnet
public import Phi44Eps.Defs.S6.Currents
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Signs as sums over currents, and the switching lemma (paper, lines 755–778)

Unnumbered facts of Section 5 on which Lemmas 5.1, 5.2 and Section 6 rest. The definitions of currents, sources, weights and clusters are those of
`Defs/S6/Currents.lean` (agreed with the architect of Section 6: one definition for the whole paper).

* `IsingNormalisation.Stmt` (lines 756, 772): the diagonal of `J` does not change the law of the Ising model, and `b` can be absorbed into `J`.
* `CurrentExpansion.Stmt` (e.ferro.current, line 774).
* `SwitchingLemma.Stmt` (line 778).
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps

/-- Every cluster of `k` contains an even number of the sites in `S` (line 778). -/
def Current.EvenOnClusters {V : Type*} [Fintype V] [DecidableEq V] (k : Current V) (S : Finset V) : Prop :=
  ∀ x : V, Even (k.cluster x ∩ S).card

/-- **The Ising model in normal form** (unnumbered facts, lines 756 and 772). Paper: "In the Ising model the diagonal of `J` does not change the law, since
`φ²(x) = b`" (first part), and "Let `b` be absorbed into the matrix `J`" (second part): the law with the parameter `b` is that of `√b σ`, where `σ` are the signs
with the matrix `bJ` and the field `√b h`. -/
def IsingNormalisation.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (b : ℝ), 0 < b → ∀ (J : Matrix X X ℝ) (h : X → ℝ),
    (∀ J' : Matrix X X ℝ, (∀ x y, x ≠ y → J' x y = J x y) → ferroLaw ⊤ b J' h = ferroLaw ⊤ b J h) ∧
    ferroLaw ⊤ b J h = (ferroLaw ⊤ 1 (b • J) (√b • h)).map fun σ x => √b * σ x

open Current in
/-- **Moments of signs as sums over currents** (e.ferro.current, line 774). Paper: "With the partition function `Z`, the exponential series gives
`Z E[σ_I] = 2^{|Λ|} ∑_{∂k=I} J^k/k!`", for signs (`g = ∞`, `b = 1`) at zero field with a matrix `J` of zero diagonal.

Form. The weights are summable over all currents, so the `tsum` is the sum. `Z` is `ferroPartition ⊤ 1 J 0`, the sum of the weights over the `2^{|Λ|}` configurations.
The diagonal of `J` is not assumed to vanish: it multiplies `Z` by `exp(½ ∑_x J(x,x))`, which is one for the paper's `J`. The entries off the diagonal may have any sign
(the paper has `J ≥ 0`). -/
def CurrentExpansion.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (J : Matrix X X ℝ), J.IsSymm →
    Summable (fun k : Current X => |weight J k|) ∧
    ∀ (ι : Type) [Fintype ι] (x : ι → X),
      (ferroPartition ⊤ 1 J 0).toReal * ferroExpect ⊤ 1 J 0 (fun σ => ∏ i, σ (x i)) =
        Real.exp ((∑ v, J v v) / 2) * 2 ^ Fintype.card X * ∑' k : Current X, if k.sources = oddSites x then weight J k else 0

open Current in
/-- **The switching lemma** (unnumbered fact, line 778; Griffiths–Hurst–Sherman, Aizenman). Paper: "Let `k` and `k'` be currents with the same couplings, and let `S` be
a family of sites of which every cluster of `k + k'` contains an even number. The switching lemma says that the total weight of the pairs with a given sum `k + k'`
does not change if `S` is added to `∂k` and to `∂k'`."

Form. The given sum is `m`; the pairs `(k, k')` with `k + k' = m` are the pairs `(k, m - k)` with `k ≤ m`, a finite set. `A` and `B` are the sources of `k` and `k'`.
`S` is a set: for a family with repetitions it is the set `oddSites` of the sites of odd multiplicity, which has the same parity in every cluster and the same effect on
the sources. Adding it to the sources is the symmetric difference. The entries of `J` may have any sign (the identity is one of binomial coefficients). Sums over all
`m`, with a test function of `k + k'` and with further currents held fixed (line 822), follow by summation. -/
def SwitchingLemma.Stmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (J : Matrix V V ℝ), J.IsSymm →
    ∀ (m : Current V) (A B S : Finset V), m.EvenOnClusters S →
      (∑ k ∈ Iic m, if k.sources = A ∧ (m - k).sources = B then weight J k * weight J (m - k) else 0) =
        ∑ k ∈ Iic m, if k.sources = symmDiff A S ∧ (m - k).sources = symmDiff B S then weight J k * weight J (m - k) else 0

end Phi44Eps
