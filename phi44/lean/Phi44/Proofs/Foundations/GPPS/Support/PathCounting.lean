module

public import Phi44.Proofs.Foundations.GPPS.Support.CurrentPath
public import Phi44.Proofs.Foundations.GPPS.Support.PathWeight
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Data.Fintype.Vector
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Counting candidate short paths on a complete block

A walk of positive length with its endpoints fixed is determined by the
list of interior vertices. A union bound over the simple paths of each
length combines this count with the edge deletion bound.
-/

open scoped ENNReal NNReal symmDiff

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

private theorem walk_middle_support {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : 0 < p.length) :
    p.support = (u :: p.support.tail.dropLast) ++ [v] := by
  cases p with
  | nil => exact (Nat.not_lt_zero _ hp).elim
  | cons h q =>
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, List.cons_append]
    congr 1
    have hh := List.dropLast_append_getLast q.support_ne_nil
    rwa [SimpleGraph.Walk.getLast_support, eq_comm] at hh

private theorem card_walks_succ_le {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableEq V] [G.LocallyFinite] (u v : V) (m : ℕ) :
    (G.finsetWalkLength (m + 1) u v).card ≤ (Fintype.card V) ^ m := by
  classical
  let I := {p : G.Walk u v // p.length = m + 1}
  let f (p : I) : List.Vector V m := ⟨p.val.support.tail.dropLast, by
    rw [List.length_dropLast, List.length_tail, SimpleGraph.Walk.length_support, p.property]
    omega⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply SimpleGraph.Walk.support_injective
    have hmid : p.val.support.tail.dropLast = q.val.support.tail.dropLast := congrArg Subtype.val h
    rw [walk_middle_support p.val (by rw [p.property]; omega),
      walk_middle_support q.val (by rw [q.property]; omega), hmid]
  rw [← G.card_set_walk_length_eq]
  exact (Fintype.card_le_of_injective f hf).trans_eq (by
    rw [Fintype.card_congr (Equiv.vectorEquivFin V m), Fintype.card_fun, Fintype.card_fin])

/-- The event that the occupied graph of a current contains a simple
path of length at most `L` between the two specified vertices. -/
def hasShortPath {V : Type} (n : Current V) (x y : V) (L : ℕ) : Prop :=
  ∃ p : (currentGraph n).Walk x y, p.IsPath ∧ p.length ≤ L

theorem shortPath_mass_le {g lam : ℝ} {N : ℕ} (S : Finset (Fin N))
    {x y : Fin N} (hxy : x ≠ y) (L : ℕ) :
    (by classical
      let : DecidableEq (Fin N) := Classical.decEq _
      exact (∑' n : Current (Fin N), if hasShortPath n x y L then
        isingWeight Finset.univ S (blockCoupling g lam N) n else 0) ≤
        (∑ m ∈ Finset.range L, (N : ℝ≥0∞) ^ m *
          (Real.toNNReal (blockExchange g lam N) : ℝ≥0∞) ^ (m + 1)) *
            blockMass g lam N (S ∆ {x, y})) := by
  classical
  let : DecidableEq (Fin N) := Classical.decEq _
  let G : SimpleGraph (Fin N) := ⊤
  let W := blockMass g lam N (S ∆ {x, y})
  let d := (Real.toNNReal (blockExchange g lam N) : ℝ≥0∞)
  let w := isingWeight (Finset.univ : Finset (Fin N)) S (blockCoupling g lam N)
  let J (m : ℕ) := (G.finsetWalkLength (m + 1) x y).filter SimpleGraph.Walk.IsPath
  let f (p : G.Walk x y) (n : Current (Fin N)) := if traverses p n then w n else 0
  have hcover (n : Current (Fin N)) : (if hasShortPath n x y L then w n else 0) ≤
      ∑ m ∈ Finset.range L, ∑ p ∈ J m, f p n := by
    by_cases hn : hasShortPath n x y L
    · obtain ⟨p, hp, hlen⟩ := hn
      let q := p.mapLe (le_top : currentGraph n ≤ G)
      have hlen' : q.length = p.length := SimpleGraph.Walk.length_mapLe _ p
      have hpos : 0 < q.length := by
        rw [hlen']
        exact Nat.pos_of_ne_zero fun hz => hxy (p.eq_of_length_eq_zero hz)
      let m := q.length - 1
      have hm : m ∈ Finset.range L := Finset.mem_range.mpr (by dsimp [m]; omega)
      have hq : q ∈ J m := by
        refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_finsetWalkLength_iff.mpr (by dsimp [m]; omega), ?_⟩
        exact SimpleGraph.Walk.IsPath.mk' (by simpa only [q, SimpleGraph.Walk.support_mapLe_eq_support]
          using hp.support_nodup)
      have htrav : traverses q n := by
        intro b hb
        have hbp : b ∈ p.edges := by simpa only [q, SimpleGraph.Walk.edges_mapLe_eq_edges] using hb
        have he : b ∈ (currentGraph n).edgeSet := p.edges_subset_edgeSet hbp
        obtain ⟨⟨a, c⟩, rfl⟩ := Sym2.mk_surjective b
        change (currentGraph n).Adj a c at he
        exact he.2
      rw [ite_eq_left (show hasShortPath n x y L from ⟨p, hp, hlen⟩),
        ← show f q n = w n from ite_eq_left htrav]
      exact (Finset.single_le_sum (f := fun p => f p n) (fun _ _ => zero_le) hq).trans
        (Finset.single_le_sum (f := fun m => ∑ p ∈ J m, f p n) (fun _ _ => zero_le) hm)
    · rw [ite_eq_right hn]
      exact zero_le
  have hswap {ι : Type} (I : Finset ι) (F : ι → Current (Fin N) → ℝ≥0∞) :
      (∑' n : Current (Fin N), ∑ i ∈ I, F i n) = ∑ i ∈ I, ∑' n, F i n := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert e I he ih => simp only [Finset.sum_insert he, ENNReal.tsum_add, ih]
  change (∑' n : Current (Fin N), if hasShortPath n x y L then w n else 0) ≤
    (∑ m ∈ Finset.range L, (N : ℝ≥0∞) ^ m * d ^ (m + 1)) * W
  calc
    _ ≤ ∑' n : Current (Fin N), ∑ m ∈ Finset.range L, ∑ p ∈ J m, f p n :=
      ENNReal.tsum_le_tsum hcover
    _ = ∑ m ∈ Finset.range L, ∑ p ∈ J m, ∑' n, f p n := by
      rw [hswap]
      exact Finset.sum_congr rfl fun m _ => hswap _ _
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro m _
      have hJ : (J m).card ≤ N ^ m := by
        exact (Finset.card_filter_le _ _).trans (by simpa using card_walks_succ_le (G := G) x y m)
      calc
        _ ≤ ∑ _p ∈ J m, d ^ (m + 1) * W := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hl, hp'⟩ := Finset.mem_filter.mp hp
          have he := block_traverses_weight_le p hp' hxy S g lam
          rw [SimpleGraph.mem_finsetWalkLength_iff.mp hl] at he
          exact he
        _ = ((J m).card : ℝ≥0∞) * (d ^ (m + 1) * W) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          rw [mul_assoc, ← Nat.cast_pow]
          exact mul_le_mul_left (Nat.cast_le.mpr hJ) _

end Phi44.Proofs.GPPSSupport
