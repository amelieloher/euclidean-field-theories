module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
public import Mathlib.Combinatorics.SimpleGraph.Paths
import Phi44.Proofs.Foundations.GPPS.Support.Multiplicity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Removing a simple path from an Ising current

One deleted traversal per edge switches the parities at the two
endpoints. For uniform exchange the weight cost is one coupling for
every edge of the path, as in GPPS Lemma 4.7.
-/

open scoped ENNReal NNReal symmDiff

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

def traverses {V : Type} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (n : Current V) : Prop :=
  ∀ b ∈ p.edges, 0 < n b

noncomputable def toggleEndpoints {V : Type} (x y : V) : Finset V := by
  classical
  exact if x = y then ∅ else {x, y}

private theorem toggleEndpoints_mem {V : Type} {x y z : V} :
    z ∈ toggleEndpoints x y ↔ (z = x ∧ z ≠ y) ∨ (z = y ∧ z ≠ x) := by
  classical
  by_cases he : x = y <;> simp [toggleEndpoints, he]
  grind

private theorem toggleEndpoints_add {V : Type} (x y z : V) :
    (by classical exact toggleEndpoints x y ∆ toggleEndpoints y z = toggleEndpoints x z) := by
  classical
  ext w
  simp only [Finset.mem_symmDiff, toggleEndpoints_mem]
  tauto

private theorem delete_cons_le {V : Type} [Fintype V] {G : SimpleGraph V} {x y z : V}
    (h : G.Adj x y) (p : G.Walk y z) (hp : (SimpleGraph.Walk.cons h p).IsPath)
    (S : Finset V) (K : Edge V → ℝ≥0) :
    (by classical exact
      (∑' n : Current V, if traverses (.cons h p) n then
        isingWeight Finset.univ S K n else 0) ≤
      (K s(x, y) : ℝ≥0∞) * ∑' n : Current V, if traverses p n then
        isingWeight Finset.univ (S ∆ toggleEndpoints x y) K n else 0) := by
  classical
  let : DecidableEq V := Classical.decEq _
  let e : Edge V := s(x, y)
  let a : Current V := Finsupp.single e 1
  let Q : Set (Current V) := {n | traverses (.cons h p) n}
  let f : Q → Current V := fun n => n.val - a
  have hn (n : Q) : 0 < n.val e := n.property e (by simp [e])
  have hd (n : Q) : f n + a = n.val := by
    apply tsub_add_cancel_of_le
    intro b
    by_cases hb : b = e
    · subst b
      rw [show a e = 1 from Finsupp.single_eq_same]
      exact Nat.succ_le_of_lt (hn n)
    · simp [a, hb]
  have hinj : Function.Injective f := by
    intro n m hnm
    apply Subtype.ext
    rw [← hd n, ← hd m, hnm]
  have hno : e ∉ p.edges := by
    have hh := hp.isTrail.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hh
    exact hh.1
  have hpath (n : Q) : traverses p (f n) := by
    intro b hb
    have hef : b ≠ e := fun he => hno (he ▸ hb)
    have hpos := n.property b (List.mem_cons_of_mem _ hb)
    rw [← hd n, Finsupp.add_apply, show a b = 0 by simp [a, hef], add_zero] at hpos
    exact hpos
  have hT : toggleEndpoints x y = {x, y} := by simp [toggleEndpoints, h.ne]
  change (∑' n, Q.indicator (isingWeight Finset.univ S K) n) ≤ _
  rw [← tsum_subtype, ← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum (g := fun n : Q => (K e : ℝ≥0∞) *
    (if traverses p (f n) then isingWeight Finset.univ (S ∆ toggleEndpoints x y) K (f n) else 0)) ?_).trans
    (ENNReal.tsum_comp_le_tsum_of_injective hinj (fun n => (K e : ℝ≥0∞) *
      (if traverses p n then isingWeight Finset.univ (S ∆ toggleEndpoints x y) K n else 0)))
  intro n
  rw [ite_eq_left (hpath n), hT]
  have h1 : (1 : ℝ≥0∞) ≤ (↑(f n e + 1) : ℝ≥0∞) := by exact_mod_cast Nat.succ_pos (f n e)
  calc
    isingWeight Finset.univ S K n.val ≤
        (↑(f n e + 1) : ℝ≥0∞) * isingWeight Finset.univ S K n.val :=
      le_mul_of_one_le_left' h1
    _ = _ := by
      rw [← hd n]
      exact isingWeight_add_single_mul S K (f n) h.ne

/-- The probability weight of traversing a given simple path, before
normalization, is bounded by the bond cost times the toggled mass. -/
theorem traverses_weight_le {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) (S : Finset V) (K : Edge V → ℝ≥0) (d : ℝ≥0)
    (hK : ∀ a b, a ≠ b → K s(a, b) = d) :
    (by classical exact
      (∑' n : Current V, if traverses p n then isingWeight Finset.univ S K n else 0) ≤
      (d : ℝ≥0∞) ^ p.length * ∑' n : Current V,
        isingWeight Finset.univ (S ∆ toggleEndpoints x y) K n) := by
  classical
  induction p generalizing S with
  | nil =>
    simp [traverses, toggleEndpoints]
    have hS : S ∆ (∅ : Finset V) = S := by ext v; simp [Finset.mem_symmDiff]
    rw [hS]
  | @cons x y z h p ih =>
    have hfirst := delete_cons_le h p hp S K
    have hnext := ih hp.of_cons (S ∆ toggleEndpoints x y)
    rw [hK x y h.ne] at hfirst
    refine hfirst.trans ((mul_le_mul_right hnext _).trans_eq ?_)
    rw [symmDiff_assoc, toggleEndpoints_add, SimpleGraph.Walk.length_cons, pow_succ]
    ac_rfl

theorem block_traverses_weight_le {N : ℕ} {G : SimpleGraph (Fin N)} {x y : Fin N}
    (p : G.Walk x y) (hp : p.IsPath) (hxy : x ≠ y) (S : Finset (Fin N)) (g lam : ℝ) :
    (by classical
      let : DecidableEq (Fin N) := Classical.decEq _
      exact (∑' n : Current (Fin N), if traverses p n then
        isingWeight Finset.univ S (blockCoupling g lam N) n else 0) ≤
        (Real.toNNReal (blockExchange g lam N) : ℝ≥0∞) ^ p.length * blockMass g lam N (S ∆ {x, y})) := by
  classical
  let : DecidableEq (Fin N) := Classical.decEq _
  dsimp only
  exact (traverses_weight_le p hp S (blockCoupling g lam N) (Real.toNNReal (blockExchange g lam N)) (fun a b h =>
    by simp [blockCoupling, Sym2.mk_isDiag_iff, h])).trans_eq (by simp [toggleEndpoints, hxy, blockMass])

end Phi44.Proofs.GPPSSupport
