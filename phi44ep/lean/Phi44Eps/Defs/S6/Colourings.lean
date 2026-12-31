module

public import Phi44Eps.Defs.S6.Currents

/-!
# Colourings of a current (paper, lines 1254–1260)

"We regard a current `k` as a graph with `k_e` edges for each pair `e`, and we colour its edges with four colours." (line 1254)
The statements that use these definitions are in `Phi44Eps.Statements.S6.ColourStatements`.
-/

@[expose] public section

open Finset

namespace Phi44Eps

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A colouring of the edges of the current `k` with the colours `κ` (paper, line 1254): the pair `e` carries the `k_e` edges
`0, …, k_e - 1`, and each of them has a colour. -/
abbrev Colouring (k : Current V) (κ : Type*) := (e : Bond V) → Fin (k e) → κ

namespace Colouring

variable {k : Current V} {κ : Type*} [DecidableEq κ]

/-- The current formed by the edges of the colour `r`. -/
def current (c : Colouring k κ) (r : κ) : Current V := fun e => #{i | c e i = r}

/-- The condition in the definition of `n(r₁,…,r₄)` (paper, line 1256): for every colour `s`, the edges of this colour have the sources
`{v_i : r_i = s}`; as everywhere this is a family, of which only the sites with an odd multiplicity count (line 772). -/
def HasSources (c : Colouring k κ) {ι : Type*} [Fintype ι] (v : ι → V) (r : ι → κ) : Prop :=
  ∀ s : κ, (c.current s).sources = oddSites fun i : {i // r i = s} => v i

omit [Fintype V] [DecidableEq V] in
/-- The currents of all colours add up to `k`. -/
theorem sum_current [Fintype κ] (c : Colouring k κ) (e : Bond V) : ∑ r, c.current r e = k e := by
  simpa [current] using (Finset.card_eq_sum_card_fiberwise (f := c e) (s := univ) (t := univ) (by simp)).symm

end Colouring

open Classical in
/-- `n(r₁,…,r₄)` (paper, line 1256): the number of colourings of `k` with four colours for which, for every colour `s`, the edges of this
colour have the sources `{v_i : r_i = s}`. The numbers of line 1258 are `n₀ = n(r,r,r,r)`, `n₁ = n(r,r,s,s)`, `n₂ = n(r,s,r,s)`,
`n₃ = n(r,s,s,r)`. -/
noncomputable def colourCount (k : Current V) (v : Fin 4 → V) (r : Fin 4 → Fin 4) : ℕ :=
  #{c : Colouring k (Fin 4) | c.HasSources v r}

open Classical in
/-- `n_*` (paper, line 1260): "the number of colourings counted in `n₁` for which the four sites are in one cluster of the edges with the
colours `r` and `s`". -/
noncomputable def connectedColourCount (k : Current V) (v : Fin 4 → V) (r s : Fin 4) : ℕ :=
  #{c : Colouring k (Fin 4) | c.HasSources v ![r, r, s, s] ∧ ∀ i, v i ∈ (c.current r + c.current s).cluster (v 0)}

open Classical in
/-- The number of ways to distribute the edges of the graph `n` over two currents `k` (colour `0`) and `k'` (colour `1`) with prescribed
parities (paper, lines 1500–1502, Step 2 of the proof of Lemma 6.7): at a site outside the set `ties` the sum of `k` is odd if and only if
the site is in `S`, and that of `k'` if and only if it is in `S'`; at a tie only the parity of the total sum is prescribed. -/
noncomputable def splitCount (n : Current V) (ties S S' : Finset V) : ℕ :=
  #{c : Colouring n (Fin 2) | ∀ x, if x ∈ ties then (x ∈ n.sources ↔ x ∈ symmDiff S S')
    else (x ∈ (c.current 0).sources ↔ x ∈ S) ∧ (x ∈ (c.current 1).sources ↔ x ∈ S')}

end Phi44Eps
