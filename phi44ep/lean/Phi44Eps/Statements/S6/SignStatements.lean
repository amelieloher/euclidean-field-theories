module

public import Phi44Eps.Defs.S6.Signs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Statements about finite sets of signs (paper, Lemmas 6.3, 6.4, 6.6, 6.7)

* `TwoCurrents.Stmt`: Lemma 6.4, with the facts of lines 1207–1210 about the bracket.
* `RemovalOfSet.Stmt`: Lemma 6.6.
* `ClusterHit.Stmt`: (e.bubble.hit) with (e.bubble.halves), Steps 1 and 2 of the proof of the upper bound (intermediate statement).
* `SignBounds.partLower.Stmt`, `SignBounds.partUpper.Stmt`: the two inequalities of Lemma 6.3, which have separate proofs.
* `Folding.Stmt`: Lemma 6.7.

`𝒱` is any `Fintype` in `Type` (sites, or pairs of a site and a number); it may be empty where no site occurs. `IsFerromagnetic J` is the hypothesis of line 1170: `J` is
symmetric and `J(u,v) ≥ 0` for `u ≠ v`; the diagonal is arbitrary and changes neither the law nor the currents. `signLaw J` is a probability measure on a finite set of
configurations (background: `FerroLawIsProbability.Stmt` for `g = ⊤`), so all expectations are finite sums.
-/

@[expose] public section

open Finset MeasureTheory

namespace Phi44Eps

/-- **Lemma 6.4, Two currents** (`l.bubble.currents`, line 1214). Paper: "For all `u,v,w,w' ∈ 𝒱`, which need not be distinct,
`[1_{w∈𝒞}]_{uv} = G(u,w)G(w,v)`, `V₂(u,v,w,w') = 2[G(w,w') - G^𝒞(w,w')]_{uv}`, `[1_{w,w'∈𝒞}]_{uv} ≤ G(w,w')(G(u,w)G(w',v) + G(u,w')G(w,v))`", where `𝒞` is the cluster of
`u` in `k + k'`.

Form. The first three clauses make the bracket meaningful and are asserted by the paper around (e.bubble.bracket) (lines 1207–1210): `𝒵` is a convergent sum with `𝒵 > 0`,
the double sum converges absolutely for every bounded `F` (all functions of the lemma are bounded), and `[1]_{uv} = G(u,v)`. `V₂` is `signedCumulant` of the core. -/
def TwoCurrents.Stmt : Prop :=
  open Classical in
  ∀ (V : Type) [Fintype V] [DecidableEq V] (J : Matrix V V ℝ), IsFerromagnetic J →
    (Summable (fun k : Current V => if k.sources = ∅ then k.weight J else 0) ∧ 0 < currentPartition J) ∧
    ∀ u v : V,
      (∀ F : Current V → Current V → ℝ, (∃ C, ∀ k k', |F k k'| ≤ C) → Summable (bracketTerm J u v F)) ∧
      currentBracket J u v (fun _ _ => 1) = signTwoPoint J u v ∧
      ∀ w w' : V,
        currentBracket J u v (fun k k' => if w ∈ (k + k').cluster u then 1 else 0) = signTwoPoint J u w * signTwoPoint J w v ∧
        signedCumulant (signLaw J) ![u, v, w, w'] =
          2 * currentBracket J u v (fun k k' => signTwoPoint J w w' - signTwoPointOff J ((k + k').cluster u) w w') ∧
        currentBracket J u v (fun k k' => if w ∈ (k + k').cluster u ∧ w' ∈ (k + k').cluster u then 1 else 0) ≤
          signTwoPoint J w w' * (signTwoPoint J u w * signTwoPoint J w' v + signTwoPoint J u w' * signTwoPoint J w v)

/-- The admissible functions of Lemma 6.6 (line 1373): `a : 𝒱 → [0,∞)`, `a ≠ 0`, which vanish outside `T`. -/
def predictorSet {V : Type*} (T : Finset V) : Set (V → ℝ) := {a | (∀ v, 0 ≤ a v) ∧ a ≠ 0 ∧ ∀ v, v ∉ T → a v = 0}

/-- The quotient `(∑ G(v,w)a(w))²/∑ a(v)G(v,w)a(w)` of (e.bubble.predict), line 1371. -/
noncomputable def predictorQuotient {V : Type*} [Fintype V] (J : Matrix V V ℝ) (a : V → ℝ) : ℝ :=
  (∑ v, ∑ w, signTwoPoint J v w * a w) ^ 2 / ∑ v, ∑ w, a v * signTwoPoint J v w * a w

/-- **Lemma 6.6, Removal of a set** (`l.bubble.predict`, line 1366). Paper: "Let `𝒯 ⊂ 𝒱` be a nonempty set. Then
`∑_{v,w}(G(v,w) - G^𝒯(v,w)) ≤ sup_a (∑ G(v,w)a(w))²/∑ a(v)G(v,w)a(w)`, where `a` runs over the functions `a : 𝒱 → [0,∞)`, `a ≠ 0`, which vanish outside `𝒯`."

Form. The supremum is Mathlib's `sSup`, so its two conditions are asserted: the set of quotients is nonempty (`𝒯` is) and bounded above (Cauchy–Schwarz). The denominators
are positive: they are at least `∑ a(v)²`, since `G ≥ 0` and `G(v,v) = 1`. -/
def RemovalOfSet.Stmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (J : Matrix V V ℝ), IsFerromagnetic J → ∀ T : Finset V, T.Nonempty →
    (predictorQuotient J '' predictorSet T).Nonempty ∧ BddAbove (predictorQuotient J '' predictorSet T) ∧
      ∑ v, ∑ w, (signTwoPoint J v w - signTwoPointOff J T v w) ≤ sSup (predictorQuotient J '' predictorSet T)

/-- **Intermediate statement for the second inequality of Lemma 6.3**: (e.bubble.hit), line 1406, together with (e.bubble.halves), line 1422 (Steps 1 and 2 of the proof,
lines 1404–1430). For every nonempty set `𝒯`, `∑_{v,w}(G(v,w) - G^𝒯(v,w)) ≤ (2χ²/B) ∑_w ρ(w,𝒯)` and `ρ(w,𝒯) ≤ 2ρ'(w,𝒯)`; so the left side is at most
`(4χ²/B) ∑_w ρ'(w,𝒯)`, which is all that Step 3 uses. `ρ'` is `hitProbability`; the sum that defines it converges absolutely. As in Lemma 6.3 the symmetry group of `J`
acts transitively, and `χ`, `B` are read at any site `u`. -/
def ClusterHit.Stmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (J : Matrix V V ℝ), IsFerromagnetic J → HasTransitiveSymmetry J →
    ∀ T : Finset V, T.Nonempty →
      (0 < currentPartition (cutMatrix J T) ∧ ∀ w, Summable (hitTerm J T w)) ∧
      ∀ u : V, ∑ v, ∑ w, (signTwoPoint J v w - signTwoPointOff J T v w) ≤
        4 * (∑ v, signTwoPoint J u v) ^ 2 / (∑ v, signTwoPoint J u v ^ 2) * ∑ w, hitProbability J T w

/-- **Lemma 6.3, Two bounds for signs, the first inequality** (`l.bubble.signs`, line 1172; proof lines 1331–1359). Paper: "Suppose that a group of permutations of `𝒱`
preserves `J` and acts transitively. Let `χ := ∑_v G(u,v)` and `B := ∑_v G(u,v)²`, which do not depend on `u`. Then for every `u ∈ 𝒱`
`χ⁴/(4B) ≤ ∑_{v₂,v₃,v₄} V₂(u,v₂,v₃,v₄) ≤ 12χ⁴/B`."

Form. The two inequalities have separate proofs and are two statements; this one also asserts that `χ` and `B` do not depend on `u`. `B ≥ G(u,u)² = 1`, so nothing is divided
by zero. -/
def SignBounds.partLower.Stmt : Prop :=
  ∀ (V : Type) [Fintype V] (J : Matrix V V ℝ), IsFerromagnetic J → HasTransitiveSymmetry J → ∀ u : V,
    (∀ u' : V, ∑ v, signTwoPoint J u' v = ∑ v, signTwoPoint J u v ∧ ∑ v, signTwoPoint J u' v ^ 2 = ∑ v, signTwoPoint J u v ^ 2) ∧
    (∑ v, signTwoPoint J u v) ^ 4 / (4 * ∑ v, signTwoPoint J u v ^ 2) ≤
      ∑ v₂, ∑ v₃, ∑ v₄, signedCumulant (signLaw J) ![u, v₂, v₃, v₄]

/-- **Lemma 6.3, Two bounds for signs, the second inequality** (`l.bubble.signs`, line 1172; proof lines 1401–1447): `∑_{v₂,v₃,v₄} V₂(u,v₂,v₃,v₄) ≤ 12χ⁴/B`. See
`SignBounds.partLower.Stmt`. -/
def SignBounds.partUpper.Stmt : Prop :=
  ∀ (V : Type) [Fintype V] (J : Matrix V V ℝ), IsFerromagnetic J → HasTransitiveSymmetry J → ∀ u : V,
    ∑ v₂, ∑ v₃, ∑ v₄, signedCumulant (signLaw J) ![u, v₂, v₃, v₄] ≤
      12 * (∑ v, signTwoPoint J u v) ^ 4 / ∑ v, signTwoPoint J u v ^ 2

/-- **Lemma 6.7, Folding** (`l.bubble.fold`, line 1461). Paper: "There is a random set `𝒢 ⊂ 𝒱₊` such that for all `u,v ∈ 𝒱₊`, also if `u = v`,
`E[G^-_𝒢(u,v)] = E[σ(u)σ(v)] - E[σ(u)σ(v̄)]`, and for every `𝒴 ⊂ 𝒱₊` the probability `ℙ(𝒴 ⊄ 𝒢)` is at most
`2 ∑_{u∈𝒴} (∑_{v∉𝒱₊} J(u,v) E[(σ(u)+σ(ū))σ(v)] + ∑_{v∈𝒱₊∖𝒴} J(u,v) E[σ(u)σ(v̄)])`."

Form. `P = 𝒱₊` and `τ u = ū` with the hypotheses `IsFolding J τ P` (lines 1454–1457). `G^-_U` is `ferroTwoPointOn ⊤ 1 (foldedMatrix J τ) U` (line 1459). The random set is
given by its law, a `RandomSubset P`: only the law is used, also for the independent copies in the proof of Lemma 6.9. One random set serves all `u`, `v` and `𝒴`. The first
sum over `v` contains `v = ū`. -/
def Folding.Stmt : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (J : Matrix V V ℝ) (τ : V → V) (P : Finset V), IsFerromagnetic J → IsFolding J τ P →
    ∃ 𝒢 : RandomSubset P,
      (∀ u ∈ P, ∀ v ∈ P,
        𝒢.expect (fun U => ferroTwoPointOn ⊤ 1 (foldedMatrix J τ) U u v) = signTwoPoint J u v - signTwoPoint J u (τ v)) ∧
      ∀ Y ⊆ P, 𝒢.prob (fun U => ¬ Y ⊆ U) ≤
        2 * ∑ u ∈ Y, (∑ v ∈ Pᶜ, J u v * ferroExpect ⊤ 1 J 0 (fun σ => (σ u + σ (τ u)) * σ v) +
          ∑ v ∈ P \ Y, J u v * signTwoPoint J u (τ v))

end Phi44Eps
