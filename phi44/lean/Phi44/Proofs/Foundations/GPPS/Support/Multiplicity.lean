module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Phi44.Proofs.Foundations.GPPS.Support.Edge
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The multiplicity-weighted edge deletion identity

Weighting by the count on a specified edge cancels the factorial cost of
removing one traversal. This controls the total multiplicity under the
reference law used in the compact-mass comparison for GPPS Lemma 4.6.
-/

open scoped ENNReal NNReal symmDiff

namespace Phi44.Proofs.GPPSSupport

open GPPS

private noncomputable def edgeFactor {V : Type} (K : Edge V → ℝ≥0)
    (e : Edge V) (k : ℕ) : ℝ≥0∞ := by
  classical
  exact ((if e.IsDiag then 0 else K e : ℝ≥0) : ℝ≥0∞) ^ k / (k.factorial : ℝ≥0∞)

private theorem bondWeight_prod {V : Type} [Fintype V] (K : Edge V → ℝ≥0) (n : Current V) :
    bondWeight K n = ∏ e : Edge V, edgeFactor K e (n e) := by
  classical
  rw [← Finsupp.prod_fintype n (edgeFactor K) (fun e => by simp [edgeFactor])]
  unfold bondWeight
  refine Finset.prod_congr rfl fun e he => ?_
  have hne := Finsupp.mem_support_iff.mp he
  by_cases hd : e.IsDiag
  · simp [edgeFactor, hd, hne]
  · simp [edgeFactor, hd]

private theorem sources_add_single {V : Type} (S : Finset V) (n : Current V)
    {x y : V} (hxy : x ≠ y) :
    letI : DecidableEq V := Classical.decEq V
    IsingSources S (n + Finsupp.single s(x, y) 1) ↔ IsingSources (S ∆ {x, y}) n := by
  classical
  have hdeg v : degree (Finsupp.single s(x, y) 1) v =
      if v ∈ ({x, y} : Finset V) then 1 else 0 := by
    unfold degree
    rw [Finsupp.sum_single_index (by simp)]
    simp [Sym2.mk_isDiag_iff, hxy, Sym2.mem_iff]
  unfold IsingSources
  simp only [degree_add, hdeg, Finset.mem_symmDiff]
  constructor <;> intro h v <;> specialize h v
  · by_cases hv : v ∈ ({x, y} : Finset V)
    · simp [hv, Nat.odd_add_one] at h ⊢
      rw [← Nat.not_even_iff_odd]
      tauto
    · simpa [hv] using h
  · by_cases hv : v ∈ ({x, y} : Finset V)
    · simp [hv, Nat.odd_add_one] at h ⊢
      rw [← Nat.not_even_iff_odd] at h
      tauto
    · simpa [hv] using h

public theorem isingWeight_add_single_mul {V : Type} [Fintype V] (S : Finset V)
    (K : Edge V → ℝ≥0) (n : Current V) {x y : V} (hxy : x ≠ y) :
    letI : DecidableEq V := Classical.decEq V
    let e : Edge V := s(x, y)
    (↑(n e + 1) : ℝ≥0∞) * isingWeight Finset.univ S K (n + Finsupp.single e 1) =
      (K e : ℝ≥0∞) * isingWeight Finset.univ (S ∆ {x, y}) K n := by
  classical
  let e : Edge V := s(x, y)
  let a : Current V := Finsupp.single e 1
  change (↑(n e + 1) : ℝ≥0∞) * isingWeight Finset.univ S K (n + a) = _
  have hs : IsingSources S (n + a) ↔ IsingSources (S ∆ {x, y}) n :=
    sources_add_single S n hxy
  simp only [isingWeight, Finset.mem_univ, implies_true, ite_true, hs]
  split
  · rw [bondWeight_prod, bondWeight_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
    have hprod : (∏ b ∈ Finset.univ.erase e, edgeFactor K b ((n + a) b)) =
        ∏ b ∈ Finset.univ.erase e, edgeFactor K b (n b) := by
      refine Finset.prod_congr rfl fun b hb => ?_
      simp [a, (Finset.mem_erase.mp hb).1]
    rw [hprod, ← mul_assoc, ← mul_assoc]
    congr 1
    have hdiag : ¬ e.IsDiag := mt Sym2.mk_isDiag_iff.mp hxy
    have hc : (↑(n e + 1) : ℝ≥0∞) ≠ 0 := by positivity
    have hct : (↑(n e + 1) : ℝ≥0∞) ≠ ⊤ := by simp
    simp only [Finsupp.add_apply, a, Finsupp.single_eq_same, edgeFactor, hdiag, ite_false,
      pow_succ, Nat.factorial_succ, Nat.cast_mul]
    change (↑(n e + 1) : ℝ≥0∞) * (((K e : ℝ≥0∞) ^ n e * K e) /
      (↑(n e + 1) * ↑(n e).factorial)) = _
    rw [← mul_div_assoc, mul_comm (↑(n e + 1) : ℝ≥0∞),
      mul_comm (↑(n e + 1) : ℝ≥0∞) (↑(n e).factorial : ℝ≥0∞),
      ENNReal.mul_div_mul_right _ _ hc hct]
    rw [mul_comm ((K e : ℝ≥0∞) ^ n e), mul_div_assoc]
  · simp

/-- The expected bond count before normalization is the bond coupling times
the partition sum with the endpoint parities switched. -/
public theorem multiplicityWeight_eq {V : Type} [Fintype V]
    (S : Finset V) (K : Edge V → ℝ≥0) {x y : V} (hxy : x ≠ y) :
    letI : DecidableEq V := Classical.decEq V
    (∑' n : Current V, (n s(x, y) : ℝ≥0∞) * isingWeight Finset.univ S K n) =
      (K s(x, y) : ℝ≥0∞) * ∑' n : Current V,
        isingWeight Finset.univ (S ∆ {x, y}) K n := by
  classical
  let e : Edge V := s(x, y)
  let a : Current V := Finsupp.single e 1
  let Q : Set (Current V) := {n | 0 < n e}
  let f : Current V ≃ Q :=
    { toFun := fun n => ⟨n + a, by simp [Q, a]⟩
      invFun := fun n => n.val - a
      left_inv := fun n => add_tsub_cancel_right n a
      right_inv := fun n => by
        apply Subtype.ext
        apply tsub_add_cancel_of_le
        intro b
        by_cases hb : b = e
        · subst b
          change a e ≤ n.val e
          rw [show a e = 1 from Finsupp.single_eq_same]
          exact Nat.succ_le_of_lt n.property
        · simp [a, hb] }
  let w (n : Current V) := (n e : ℝ≥0∞) * isingWeight Finset.univ S K n
  have hw : w = Q.indicator w := by
    funext n
    by_cases hn : n ∈ Q
    · rw [Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hn]
      have he : n e = 0 := Nat.eq_zero_of_not_pos hn
      simp [w, he]
  change (∑' n, w n) = _
  rw [hw, ← tsum_subtype, ← f.tsum_eq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  simpa only [w, f, Equiv.coe_fn_mk, a, e, Finsupp.add_apply, Finsupp.single_eq_same] using
    isingWeight_add_single_mul S K n hxy

end Phi44.Proofs.GPPSSupport
