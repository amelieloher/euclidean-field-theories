module

public import Phi44Eps.Defs.S6.Colourings

/-!
# Four colours, and the exchange along a path: statements (paper, Lemma 6.5 and Step 2 of Lemma 6.7)

These three statements are finite combinatorics: they read no law and no weight, and no infinite sum occurs.
* `FourColourSquares.Stmt`: the display (e.bubble.squares) of the proof of Lemma 6.5 (intermediate statement).
* `FourColours.Stmt`: Lemma 6.5.
* `PathExchange.Stmt`: the exchange along a path in Step 2 of the proof of Lemma 6.7 (intermediate statement).
-/

@[expose] public section

namespace Phi44Eps

/-- **Intermediate statement for Lemma 6.5** (e.bubble.squares, line 1278, proved in Steps 2 and 3, lines 1276–1322): `n₀² ≤ n₁² + n₂² + n₃²` for every
current `k` and all sites `v₁, …, v₄`. It contains the positivity of the moments of random signs and does not use the switching lemma.

Form: the numbers are read at two different colours `r`, `s`. The paper says "By symmetry these numbers do not depend on `r` and `s`" (line 1260); here the inequality
is stated for every choice. -/
def FourColourSquares.Stmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (k : Current V) (v : Fin 4 → V) (r s : Fin 4), r ≠ s →
    colourCount k v ![r, r, r, r] ^ 2 ≤
      colourCount k v ![r, r, s, s] ^ 2 + colourCount k v ![r, s, r, s] ^ 2 + colourCount k v ![r, s, s, r] ^ 2

/-- **Lemma 6.5, Four colours** (`l.bubble.colours`, line 1262). Paper: "For every current `k` and all sites `v₁, …, v₄` we have `n₁n₂ ≤ n_*(n₁ + n₂)`."

Form: `n₁ = colourCount k v ![r,r,s,s]`, `n₂ = colourCount k v ![r,s,r,s]`, `n_* = connectedColourCount k v r s`, for all colours `r ≠ s` (line 1256; the numbers do not
depend on the choice). The sites need not be distinct. The inequality is between natural numbers. -/
def FourColours.Stmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (k : Current V) (v : Fin 4 → V) (r s : Fin 4), r ≠ s →
    colourCount k v ![r, r, s, s] * colourCount k v ![r, s, r, s] ≤
      connectedColourCount k v r s * (colourCount k v ![r, r, s, s] + colourCount k v ![r, s, r, s])

/-- **Intermediate statement for Lemma 6.7** (Step 2 of its proof, line 1502). Paper: "Let `v ∉ 𝒢`. Then a path without repeated sites in this graph joins `v` to a
tie. We let the edges of the path change from `k` to `k'` and from `k'` to `k`. This changes the parities of `k` and `k'` at the two ends of the path and at no other
site. At a tie only the parity of the sum matters. So the exchange turns the condition of the first expectation into that of the second one."

Form: `n = k + k'` is the fixed graph, and `splitCount n ties S S'` counts the ways to distribute its edges over `k` and `k'` such that outside the ties `∂k = S` and
`∂k' = S'`, while at a tie only the parity of the total is fixed. If the cluster of `v` contains a tie, then raising `k(v)` by one or `k'(v)` by one gives the same
number. (All these distributions have the same weight `J^n/n!`, since a weight `J^k J^{k'}/(k! k'!)` is `J^n/n!` times the number of colourings that give `(k, k')`.)
For `v` itself a tie both sides are the same number.

In the use, `S = symmDiff {u} O` and `S' = ∅`, where `O` is the set of the ties `x` with `t(x)` odd: at a tie the paper's condition is that `k(x) + k'(x) + t(x)` is even
(e.bubble.spinsum, line 1491). -/
def PathExchange.Stmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (n : Current V) (ties S S' : Finset V) (v : V), (∃ t ∈ ties, t ∈ n.cluster v) →
    splitCount n ties (symmDiff S {v}) S' = splitCount n ties S (symmDiff S' {v})

end Phi44Eps
