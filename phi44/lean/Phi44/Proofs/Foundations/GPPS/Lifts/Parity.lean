module

public import Phi44.Proofs.Foundations.GPPS.Lifts.BlockWeights
public import Phi44.Proofs.Foundations.GPPS.Lifts.Counting
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The source parity of a complete Ising block -/

open Finset Filter Phi44.GPPS
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPS.Lifts

private theorem sum_degree_even {X : Type} [Fintype X] (n : Current X) :
    Even (∑ x, degree n x) := by
  classical
  unfold degree Finsupp.sum
  rw [Finset.sum_comm]
  apply Finset.even_sum
  intro e _
  by_cases he : e.IsDiag
  · simp [he]
  · have hh (x : X) : (if x ∈ e ∧ ¬ e.IsDiag then n e else 0) =
        if x ∈ e.toFinset then n e else 0 := by
      simp [Sym2.mem_toFinset, he]
    simp_rw [hh]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, Sym2.card_toFinset_of_not_isDiag _ he]
    exact ⟨n e, two_mul _⟩

private theorem blockMass_odd_zero (g lam : ℝ) (N : ℕ) {S : Finset (Fin N)} (hS : Odd S.card) :
    blockMass g lam N S = 0 := by
  classical
  unfold blockMass
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  unfold isingWeight
  apply ite_eq_right
  intro h
  have he := (Finset.even_sum_iff_even_card_odd (s := univ) (degree n)).mp (sum_degree_even n)
  have heq : (univ.filter fun i => Odd (degree n i)) = S := by
    ext i
    simp [h i]
  rw [heq] at he
  exact (Nat.not_even_iff_odd.mpr hS) he

public theorem singleMoment_odd_zero (h : Phi44.GPPSBlockMoments.Stmt)
    (g lam : ℝ) (hg : 0 < g) {p : ℕ} (hp : Odd p) :
    singleMoment g lam p = 0 := by
  have hz : (fun N => (spinScale g N * (N : ℝ)) ^ p *
      (blockMass g lam N (blockMarks N 0 p) / blockMass g lam N ∅).toReal) =ᶠ[atTop]
      (fun _ => 0) := (eventually_ge_atTop p).mono fun N hN => by
        dsimp only
        rw [blockMass_odd_zero g lam N (by rwa [card_marks N p hN])]
        simp
  exact tendsto_nhds_unique ((h g hg lam p).2.2.2.congr' hz) tendsto_const_nhds

private theorem card_toggle_odd {N a d : ℕ} (ha : a ≤ N) (f : Fin d → Fin N)
    (h : Odd (a + d)) : Odd (toggleMarks (blockMarks N 0 a) f).card := by
  classical
  let S := blockMarks N 0 a
  let k (i : Fin N) := (if i ∈ S then 1 else 0) + histogram f i
  have heq : toggleMarks S f = univ.filter (fun i => Odd (k i)) := by
    ext i
    have hh : histogram f i = (univ.filter fun j => f j = i).card := by
      unfold histogram
      congr 1
      ext j
      simp
    simp [toggleMarks, k, hh]
  rw [heq, ← Finset.odd_sum_iff_odd_card_odd]
  unfold k
  rw [Finset.sum_add_distrib, histogram_total, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simpa [S, card_marks _ _ ha] using h

public theorem localMass_odd_zero (g lam : ℝ) {N a d : ℕ} (ha : a ≤ N) (hp : Odd (a + d))
    (ok : (Fin d → Fin N) → Prop) : localMass g lam N a d ok = 0 := by
  classical
  unfold localMass
  have h (f : Fin d → Fin N) : blockMass g lam N (toggleMarks (blockMarks N 0 a) f) = 0 :=
    blockMass_odd_zero g lam N (card_toggle_odd ha f hp)
  simp [h]

end Phi44.Proofs.GPPS.Lifts
