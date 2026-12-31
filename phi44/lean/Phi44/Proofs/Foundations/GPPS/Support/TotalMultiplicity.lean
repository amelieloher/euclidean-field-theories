module

public import Phi44.Proofs.Foundations.GPPS.Support.ExchangeTilt
import Phi44.Proofs.Foundations.GPPS.Support.Multiplicity
import Phi44.Proofs.Foundations.GPPS.Support.Relabel
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Fintype.BigOperators

/-! # The unnormalized first moment of total multiplicity

The count of possible deleted bonds depends on how many endpoints are
already marked. Keeping these counts separate gives the size estimate
needed to compare event probabilities on a compact mass interval.
-/

open scoped ENNReal NNReal symmDiff

@[expose] public section

namespace Phi44.Proofs.GPPSSupport

open GPPS

noncomputable def multiplicityMass (g lam : ℝ) (N : ℕ) (S : Finset (Fin N)) : ℝ≥0∞ :=
  ∑' n : Current (Fin N), (multiplicity n : ℝ≥0∞) *
    isingWeight Finset.univ S (blockCoupling g lam N) n

private theorem diag_multiplicityWeight {V : Type} [Fintype V] (S : Finset V)
    (K : Edge V → ℝ≥0) (n : Current V) {e : Edge V} (hd : e.IsDiag) :
    (n e : ℝ≥0∞) * isingWeight Finset.univ S K n = 0 := by
  classical
  by_cases hn : n e = 0
  · simp [hn]
  have hw : bondWeight K n = 0 := by
    unfold bondWeight Finsupp.prod
    exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hn) (by simp [hd])
  simp only [isingWeight, Finset.mem_univ, implies_true, ite_true, hw, ite_self, mul_zero]

private theorem toggle_card {V : Type} [DecidableEq V] (S : Finset V) {x y : V}
    (hxy : x ≠ y) :
    (S ∆ {x, y}).card = S.card - (if x ∈ S then 1 else 0) - (if y ∈ S then 1 else 0) +
      (if x ∈ S then 0 else 1) + (if y ∈ S then 0 else 1) := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  swap
  · exact Finset.disjoint_left.mpr fun z hz hz' =>
      (Finset.mem_sdiff.mp hz').2 (Finset.mem_sdiff.mp hz).1
  have he : S \ {x, y} = (S.erase x).erase y := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]
    tauto
  rw [he, Finset.card_erase_eq_ite, Finset.card_erase_eq_ite]
  simp only [Finset.mem_erase, hxy.symm, ne_eq, not_false_eq_true, true_and]
  have hf : ({x, y} : Finset V) \ S = ({x, y} : Finset V).filter (· ∉ S) := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_filter]
  rw [hf]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [Finset.filter_insert, Finset.filter_singleton, hx, hy, hxy]

private theorem toggle_mass_le {g lam : ℝ} {N : ℕ} (S : Finset (Fin N))
    (x y : Fin N) :
    letI : DecidableEq (Fin N) := Classical.decEq _
    let k := S.card
    (if x = y then 0 else blockMass g lam N (S ∆ {x, y})) ≤
      blockMass g lam N (blockMarks N 0 (k + 2)) +
      (if x ∈ S then blockMass g lam N S else 0) +
      (if y ∈ S then blockMass g lam N S else 0) +
      (if x ∈ S ∧ y ∈ S then blockMass g lam N (blockMarks N 0 (k - 2)) else 0) := by
  let : DecidableEq (Fin N) := Classical.decEq _
  dsimp only
  by_cases he : x = y
  · simp [he]
  rw [ite_eq_right he, blockMass_eq_marks_card (S ∆ {x, y}), toggle_card S he]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
    simp only [hx, hy, ite_true, ite_false, true_and, false_and, and_false, add_zero, Nat.sub_zero]
  · have hcard : S.card - 1 - 1 = S.card - 2 := by omega
    rw [hcard]
    exact le_add_left (le_refl _)
  · have hk : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
    rw [Nat.sub_add_cancel hk, ← blockMass_eq_marks_card S]
    exact le_add_left (le_refl _)
  · have hk : 1 ≤ S.card := Finset.card_pos.mpr ⟨y, hy⟩
    rw [Nat.sub_add_cancel hk, ← blockMass_eq_marks_card S]
    exact le_add_left (le_refl _)
  · rfl

theorem multiplicityMass_le (g lam : ℝ) (N : ℕ) (S : Finset (Fin N)) :
    let k := S.card
    multiplicityMass g lam N S ≤ (Real.toNNReal (blockExchange g lam N) : ℝ≥0∞) *
      ((N : ℝ≥0∞) * N * blockMass g lam N (blockMarks N 0 (k + 2)) +
        ((k : ℝ≥0∞) * N + (N : ℝ≥0∞) * k) * blockMass g lam N S +
        (k : ℝ≥0∞) * k * blockMass g lam N (blockMarks N 0 (k - 2))) := by
  classical
  let : DecidableEq (Fin N) := Classical.decEq _
  dsimp only
  let V := Fin N
  let K := blockCoupling g lam N
  let w := isingWeight (Finset.univ : Finset V) S K
  let d : ℝ≥0∞ := (Real.toNNReal (blockExchange g lam N) : ℝ≥0)
  let W := blockMass g lam N S
  let A := blockMass g lam N (blockMarks N 0 (S.card + 2))
  let B := blockMass g lam N (blockMarks N 0 (S.card - 2))
  let f (z : V × V) := if z.1 = z.2 then 0 else blockMass g lam N (S ∆ {z.1, z.2})
  have hf (z : V × V) : (∑' n : Current V, (n s(z.1, z.2) : ℝ≥0∞) * w n) = d * f z := by
    by_cases hz : z.1 = z.2
    · have hdiag : (s(z.1, z.2) : Edge V).IsDiag := Sym2.mk_isDiag_iff.mpr hz
      have hz' := fun n : Current V => diag_multiplicityWeight S K n hdiag
      simp only [f, ite_eq_left hz, mul_zero]
      exact (tsum_congr hz').trans tsum_zero
    · rw [multiplicityWeight_eq S K hz]
      simp only [K, blockCoupling, Sym2.mk_isDiag_iff, hz, ite_false, d, f, blockMass]
  have htotal (n : Current V) : (multiplicity n : ℝ≥0∞) * w n ≤
      ∑ z : V × V, (n s(z.1, z.2) : ℝ≥0∞) * w n := by
    have hh := ENNReal.tsum_le_tsum_comp_of_surjective (Sym2.mk_surjective (α := V))
      (fun e => (n e : ℝ≥0∞) * w n)
    rw [tsum_fintype, tsum_fintype, ← Finset.sum_mul] at hh
    simpa only [multiplicity, Finsupp.sum_fintype n (fun _ k => k) (fun _ => rfl), Nat.cast_sum, Function.uncurry] using hh
  have hsum (I : Finset (V × V)) :
      (∑' n : Current V, ∑ z ∈ I, (n s(z.1, z.2) : ℝ≥0∞) * w n) =
        ∑ z ∈ I, (∑' n : Current V, (n s(z.1, z.2) : ℝ≥0∞) * w n) := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert e I he ih => simp only [Finset.sum_insert he, ENNReal.tsum_add, ih]
  have hleft : (∑ z : V × V, if z.1 ∈ S then W else 0) = (S.card : ℝ≥0∞) * N * W := by
    rw [← Finset.sum_filter, ← Finset.univ_product_univ]
    have hfilter : ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
        (fun z => z.1 ∈ S) = S ×ˢ Finset.univ := by ext; simp
    rw [hfilter]
    simp [V, nsmul_eq_mul, mul_assoc]
  have hright : (∑ z : V × V, if z.2 ∈ S then W else 0) = (N : ℝ≥0∞) * S.card * W := by
    rw [← Finset.sum_filter, ← Finset.univ_product_univ]
    have hfilter : ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
        (fun z => z.2 ∈ S) = Finset.univ ×ˢ S := by ext; simp
    rw [hfilter]
    simp [V, nsmul_eq_mul, mul_assoc]
  have hboth : (∑ z : V × V, if z.1 ∈ S ∧ z.2 ∈ S then B else 0) =
      (S.card : ℝ≥0∞) * S.card * B := by
    rw [← Finset.sum_filter, ← Finset.univ_product_univ]
    have hfilter : ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
        (fun z => z.1 ∈ S ∧ z.2 ∈ S) = S ×ˢ S := by ext; simp
    rw [hfilter]
    simp [nsmul_eq_mul, mul_assoc]
  calc
    multiplicityMass g lam N S ≤ ∑' n : Current V, ∑ z : V × V,
        (n s(z.1, z.2) : ℝ≥0∞) * w n := ENNReal.tsum_le_tsum htotal
    _ = d * ∑ z : V × V, f z := by rw [hsum]; simp_rw [hf, Finset.mul_sum]
    _ ≤ d * ∑ z : V × V, (A + (if z.1 ∈ S then W else 0) +
        (if z.2 ∈ S then W else 0) + (if z.1 ∈ S ∧ z.2 ∈ S then B else 0)) :=
      mul_le_mul_right (Finset.sum_le_sum fun (z : V × V) _ => by
        simpa only [f, A, B, W] using toggle_mass_le (g := g) (lam := lam) S z.1 z.2) _
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, hleft, hright, hboth, add_mul, add_assoc,
        V, A, B, W, d]

end Phi44.Proofs.GPPSSupport
