module

public import Phi44Eps.Defs.Core.Ferromagnet
public import Phi44Eps.Defs.Core.Cumulant
public import Phi44Eps.Defs.S6.Currents
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Signs, two currents, removal of a set, random subsets (paper, lines 1163–1212, 1361–1462)

Definitions that the statements of Section 6 about a finite set `𝒱` of signs share.
* `signLaw J` is the law of the signs with the weight (e.bubble.law); it is the finite ferromagnet of the core with `g = ∞`, `b = 1` and no field, so nothing new is
  defined. `signTwoPoint J u v` is `G(u,v) = E[σ(u)σ(v)]`.
* `ferroTwoPointOn g b J S u v` is the two-point function of the ferromagnet on the subset `S` with the restricted matrix, and zero if `u` or `v` is not in `S`. It
  gives `G^𝒰` (line 1212, `S = 𝒱 ∖ 𝒰`), `G^-_𝒰` (line 1459) and `G̃_𝒮` (line 1577).
* `currentPartition`, `currentBracket` are `𝒵` and `[F]_{uv}` (e.bubble.bracket).
* `RandomSubset S` is the law of a random subset of a finite set. All random sets of the section take values in the subsets of a fixed finite set, and only their law
  is used, so a probability space is the finite set of subsets with nonnegative weights of total mass one.
-/

@[expose] public noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps

/-! ### Signs -/

section Signs

variable {V : Type*} [Fintype V]

/-- The law of signs `σ(u) ∈ {-1,1}`, `u ∈ 𝒱`, with the weight `exp(½ ∑ J(u,v)σ(u)σ(v))` (e.bubble.law, line 1167). -/
abbrev signLaw (J : Matrix V V ℝ) : Measure (V → ℝ) := ferroLaw ⊤ 1 J 0

/-- `G(u,v) = E[σ(u)σ(v)]` for the signs with the couplings `J` (line 1170). -/
abbrev signTwoPoint (J : Matrix V V ℝ) (u v : V) : ℝ := ferroTwoPoint ⊤ 1 J 0 u v

/-- "A group of permutations of `𝒱` preserves `J` and acts transitively" (line 1174). There is such a group if and only if the group of all permutations that preserve `J`
is transitive, that is, any site can be moved to any other one by a permutation that preserves `J`. -/
def HasTransitiveSymmetry {V : Type*} (J : Matrix V V ℝ) : Prop :=
  ∀ u v : V, ∃ τ : Equiv.Perm V, τ u = v ∧ ∀ a b, J (τ a) (τ b) = J a b

end Signs

open Classical in
/-- The two-point function at zero field of the ferromagnet on the finite subset `S` of `X` with the restriction of the matrix `J` to `S`, and zero if one of the points is
not in `S` (lines 1212, 1459, 1577). -/
def ferroTwoPointOn {X : Type*} (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (S : Finset X) (x y : X) : ℝ :=
  if h : x ∈ S ∧ y ∈ S then ferroTwoPoint g b (fun u v : S => J u v) 0 ⟨x, h.1⟩ ⟨y, h.2⟩ else 0

section Currents

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G^𝒰(w,w')`: "the two-point function of the signs on `𝒱 ∖ 𝒰` with the same couplings, and zero if `w` or `w'` is in `𝒰`" (line 1212). -/
abbrev signTwoPointOff (J : Matrix V V ℝ) (U : Finset V) (w w' : V) : ℝ := ferroTwoPointOn ⊤ 1 J Uᶜ w w'

/-! ### Two currents -/

/-- `𝒵`, the sum of `J^k/k!` over all currents `k` without sources (line 1207). -/
def currentPartition (J : Matrix V V ℝ) : ℝ := ∑' k : Current V, if k.sources = ∅ then k.weight J else 0

/-- The term of the pair `(k,k')` in `[F]_{uv}` (e.bubble.bracket, line 1209), before the division by `𝒵²`: it is zero unless `∂k = {u,v}` and `∂k' = ∅`. If `u = v`, then
`∂k = {u,v}` means `∂k = ∅` (line 1227). -/
def bracketTerm (J : Matrix V V ℝ) (u v : V) (F : Current V → Current V → ℝ) (p : Current V × Current V) : ℝ :=
  if p.1.sources = oddSites ![u, v] ∧ p.2.sources = ∅ then p.1.weight J * p.2.weight J * F p.1 p.2 else 0

/-- `[F]_{uv} = 𝒵⁻² ∑_{∂k={u,v}} ∑_{∂k'=∅} (J^k/k!) (J^{k'}/k'!) F(k,k')` (e.bubble.bracket, line 1209). The double sum is a sum over pairs; for bounded `F` it converges
absolutely (asserted in `TwoCurrents.Stmt`), so the order does not matter. -/
def currentBracket (J : Matrix V V ℝ) (u v : V) (F : Current V → Current V → ℝ) : ℝ :=
  (currentPartition J ^ 2)⁻¹ * ∑' p : Current V × Current V, bracketTerm J u v F p

/-- The couplings `J` with the entry zero at every pair that meets `T`. A current with these couplings has a nonzero weight only if it has no edge at `T`; so the currents on
`𝒱 ∖ T` with the couplings `J` (line 1420) are the currents on `𝒱` with this matrix. -/
def cutMatrix (J : Matrix V V ℝ) (T : Finset V) : Matrix V V ℝ := fun u v => if u ∈ T ∨ v ∈ T then 0 else J u v

open Classical in
/-- The term of the pair `(k,k')` in `ρ'(w,T)` (line 1420), before the normalisation: two currents without sources, `k` on `𝒱` and `k'` on `𝒱 ∖ T`, for which the cluster of
`w` in `k + k'` meets `T`. -/
def hitTerm (J : Matrix V V ℝ) (T : Finset V) (w : V) (p : Current V × Current V) : ℝ :=
  if p.1.sources = ∅ ∧ p.2.sources = ∅ ∧ ¬ Disjoint ((p.1 + p.2).cluster w) T then p.1.weight J * p.2.weight (cutMatrix J T) else 0

/-- `ρ'(w,T)` (line 1420): the probability that the cluster of `w` in the sum of two independent currents without sources, one on `𝒱` and one on `𝒱 ∖ T`, meets `T`. -/
def hitProbability (J : Matrix V V ℝ) (T : Finset V) (w : V) : ℝ :=
  (currentPartition J * currentPartition (cutMatrix J T))⁻¹ * ∑' p : Current V × Current V, hitTerm J T w p

end Currents

/-! ### Random subsets of a finite set -/

/-- The law of a random subset of the finite set `S`: nonnegative weights of the subsets of `S` with the sum one. Weights of other sets are never read. -/
structure RandomSubset {X : Type*} (S : Finset X) where
  /-- The probability of the value `U ⊆ S`. -/
  law : Finset X → ℝ
  nonneg : ∀ U, 0 ≤ law U
  sum_eq_one : ∑ U ∈ S.powerset, law U = 1

namespace RandomSubset

variable {X : Type*} {S : Finset X}

/-- `E[F(𝒢)]` for a function `F` of the random set. -/
def expect (𝒢 : RandomSubset S) (F : Finset X → ℝ) : ℝ := ∑ U ∈ S.powerset, 𝒢.law U * F U

open Classical in
/-- `ℙ(𝒢 has the property p)`. -/
def prob (𝒢 : RandomSubset S) (p : Finset X → Prop) : ℝ := 𝒢.expect fun U => if p U then 1 else 0

theorem expect_const (𝒢 : RandomSubset S) (c : ℝ) : 𝒢.expect (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, 𝒢.sum_eq_one, one_mul]

theorem expect_mono (𝒢 : RandomSubset S) {F F' : Finset X → ℝ} (h : ∀ U ⊆ S, F U ≤ F' U) : 𝒢.expect F ≤ 𝒢.expect F' :=
  Finset.sum_le_sum fun U hU => mul_le_mul_of_nonneg_left (h U (Finset.mem_powerset.1 hU)) (𝒢.nonneg U)

/-- The random set that is always equal to `U`. -/
def const {U : Finset X} (h : U ⊆ S) : RandomSubset S where
  law := open Classical in fun U' => if U' = U then 1 else 0
  nonneg U' := by split_ifs <;> norm_num
  sum_eq_one := by simp [h]

end RandomSubset

/-! ### Folding -/

section Folding

variable {V : Type*}

/-- The folded couplings `J^-(u,v) = J(u,v) - J(u,v̄)` (e.bubble.Jminus, line 1456), for the involution `τ : u ↦ ū`. -/
def foldedMatrix (J : Matrix V V ℝ) (τ : V → V) : Matrix V V ℝ := fun u v => J u v - J u (τ v)

/-- The hypotheses of Lemma 6.7 (line 1454 and e.bubble.Jminus): `τ` is an involution that preserves `J`; `P` is `𝒱₊`, `𝒱₋` is its image, and `𝒱₀` is the rest, whose sites
are fixed. So `𝒱` is the disjoint union of the three sets, `τ` exchanges `𝒱₊` and `𝒱₋`, and `J^-(u,v) ≥ 0` for all `u ≠ v` in `𝒱₊`. -/
structure IsFolding (J : Matrix V V ℝ) (τ : V → V) (P : Finset V) : Prop where
  involutive : Function.Involutive τ
  map_eq : ∀ u v, J (τ u) (τ v) = J u v
  not_mem_of_mem : ∀ u ∈ P, τ u ∉ P
  fixed : ∀ u, u ∉ P → τ u ∉ P → τ u = u
  nonneg : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → 0 ≤ foldedMatrix J τ u v

end Folding

end Phi44Eps
