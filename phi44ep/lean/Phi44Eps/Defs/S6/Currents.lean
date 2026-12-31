module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Currents on a finite set of sites (paper, lines 772–778)

Definitions only: currents, their sources, weights, graph and clusters. The paper: "Let `b` be absorbed into the matrix `J`, and let its
diagonal be zero. A *current* `k` assigns to every pair `e` of distinct sites a number `k_e ∈ {0,1,2,…}`. Its *sources* are the sites `x` for
which `∑_{e ∋ x} k_e` is odd. We write `∂k = I` if these are the sites with an odd multiplicity in `I`." (line 772), "The *clusters* of `k`
are the connected components of the graph whose edges are the pairs with `k_e > 0`" (line 778).

The diagonal of `J` is never read here (a bond joins two distinct sites), so no hypothesis on it is needed.
-/

@[expose] public section

open Finset

namespace Phi44Eps

/-- The pairs `e` of distinct sites (paper, line 772). -/
abbrev Bond (V : Type*) := {e : Sym2 V // ¬ e.IsDiag}

/-- A current (paper, line 772): a number `k_e ∈ {0,1,2,…}` for every pair `e` of distinct sites. -/
abbrev Current (V : Type*) := Bond V → ℕ

/-- The coupling `J_e = J(u,v)` of the pair `e = {u,v}`. The formula is the mean of `J(u,v)` and `J(v,u)`; every matrix `J` of the paper is
symmetric, and then it is `J(u,v)` (`bondCoupling_mk`). -/
noncomputable def bondCoupling {V : Type*} (J : Matrix V V ℝ) (e : Bond V) : ℝ :=
  Sym2.lift ⟨fun u v => (J u v + J v u) / 2, fun u v => by ring⟩ e.1

/-- The sites with an odd multiplicity in the finite family `x` of sites, which need not be distinct (paper, line 772: "We write `∂k = I` if
these are the sites with an odd multiplicity in `I`"). -/
def oddSites {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] (x : ι → V) : Finset V :=
  {v | Odd #{i | x i = v}}

namespace Current

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `∑_{e ∋ x} k_e` (paper, line 772). -/
def degree (k : Current V) (x : V) : ℕ := ∑ e : Bond V, if x ∈ e.1 then k e else 0

/-- The sources `∂k` of a current: the sites `x` for which `∑_{e ∋ x} k_e` is odd (paper, line 772). -/
def sources (k : Current V) : Finset V := {x | Odd (k.degree x)}

/-- The weight `J^k/k! = ∏_e J_e^{k_e}/k_e!` (e.ferro.current, paper, line 774). -/
noncomputable def weight (J : Matrix V V ℝ) (k : Current V) : ℝ :=
  ∏ e : Bond V, bondCoupling J e ^ k e / (k e).factorial

omit [Fintype V] [DecidableEq V] in
/-- The graph of a current: its edges are the pairs with `k_e > 0` (paper, line 778). -/
def graph (k : Current V) : SimpleGraph V where
  Adj u v := ∃ h : ¬ s(u, v).IsDiag, 0 < k ⟨s(u, v), h⟩
  symm := ⟨fun u v ⟨h, hk⟩ => by
    have e : s(v, u) = s(u, v) := Sym2.eq_swap
    exact ⟨e ▸ h, by simpa only [e] using hk⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

open Classical in
/-- The cluster of the site `u`: the connected component of `u` in the graph of `k` (paper, line 778). It contains `u`. -/
noncomputable def cluster (k : Current V) (u : V) : Finset V := {v | k.graph.Reachable u v}

end Current

section Sanity

variable {V : Type*}

theorem bondCoupling_mk {J : Matrix V V ℝ} (hJ : J.IsSymm) {u v : V} (h : ¬ s(u, v).IsDiag) :
    bondCoupling J ⟨s(u, v), h⟩ = J u v := by
  have : J v u = J u v := hJ.apply u v
  simp [bondCoupling, this]

variable [Fintype V]

theorem Current.self_mem_cluster (k : Current V) (u : V) : u ∈ k.cluster u := by
  simp [Current.cluster]

variable [DecidableEq V]

theorem mem_oddSites_pair {u v w : V} : w ∈ oddSites ![u, v] ↔ ¬ (u = w ↔ v = w) := by
  rw [oddSites, Finset.mem_filter, Finset.card_filter, Fin.sum_univ_two]
  by_cases hu : u = w <;> by_cases hv : v = w <;> simp [hu, hv, Nat.not_odd_iff_even]

/-- Two equal sources cancel. -/
theorem oddSites_pair_self (u : V) : oddSites ![u, u] = ∅ := by
  ext w
  simp [mem_oddSites_pair]

theorem oddSites_pair {u v : V} (h : u ≠ v) : oddSites ![u, v] = {u, v} := by
  ext w
  rw [mem_oddSites_pair, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hw
    by_cases hu : u = w
    · exact .inl hu.symm
    · by_cases hv : v = w
      · exact .inr hv.symm
      · exact absurd (iff_of_false hu hv) hw
  · rintro (rfl | rfl) hw
    · exact h (hw.1 rfl).symm
    · exact h (hw.2 rfl)

end Sanity

end Phi44Eps
