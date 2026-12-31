module

public import Phi44.Proofs.Foundations.GPPS.Lifts.Counting
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Reindexing all exterior bundles by labeled copies -/

open Finset
open scoped ENNReal

namespace Phi44.Proofs.GPPS.Lifts

private theorem allocation_weight {X : Type} [Fintype X] {k : ℕ} (c : ℝ≥0∞)
    (q : Allocation X k) : by
    classical
    exact (∏ x, c ^ q.val x / ((q.val x).factorial : ℝ≥0∞)) =
      (c ^ k / (k.factorial : ℝ≥0∞)) *
        ∑ f : Fin k → X, if allocation f = q then 1 else 0 := by
  classical
  simpa only [mul_ite, mul_one, mul_zero, tsum_ite_eq] using
    sum_labeled_bond c (fun q' => if q' = q then 1 else 0)

public theorem sum_labeled_bundles {E : Type} [Fintype E] {X : E → Type}
    [∀ e, Fintype (X e)] (k : E → ℕ) (c : E → ℝ≥0∞)
    (F : ((e : E) → Allocation (X e) (k e)) → ℝ≥0∞) : by
  classical
  exact (∑' q : (e : E) → Allocation (X e) (k e),
      (∏ e, ∏ x, c e ^ (q e).val x / (((q e).val x).factorial : ℝ≥0∞)) * F q) =
      (∏ e, c e ^ k e / ((k e).factorial : ℝ≥0∞)) *
        ∑ w : (e : E) → Fin (k e) → X e, F (fun e => allocation (w e)) := by
  classical
  let (e : E) : Finite (Allocation (X e) (k e)) := allocation_finite (k e)
  let (e : E) : Fintype (Allocation (X e) (k e)) := Fintype.ofFinite _
  let C := ∏ e, c e ^ k e / ((k e).factorial : ℝ≥0∞)
  let alloc (w : (e : E) → Fin (k e) → X e) (e : E) := allocation (w e)
  have he (q : (e : E) → Allocation (X e) (k e)) :
      (∏ e, ∏ x, c e ^ (q e).val x / (((q e).val x).factorial : ℝ≥0∞)) =
        C * ∑ w : (e : E) → Fin (k e) → X e, if alloc w = q then 1 else 0 := by
    simp_rw [allocation_weight, Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : alloc w = q
    · simp [hw, show ∀ e, allocation (w e) = q e from congrFun hw]
    · rw [ite_eq_right hw]
      obtain ⟨e, he⟩ : ∃ e, allocation (w e) ≠ q e := by
        by_contra! h
        exact hw (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)
  rw [tsum_fintype]
  change _ = C * _
  calc
    _ = ∑ q, C * (∑ w, if alloc w = q then (1 : ℝ≥0∞) else 0) * F q :=
      Finset.sum_congr rfl fun q _ => congrArg (· * F q) (he q)
    _ = C * (∑ q, ∑ w, if alloc w = q then F q else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [mul_assoc, Finset.sum_mul]
      simp only [ite_mul, one_mul, zero_mul]
    _ = _ := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      simp [alloc]

end Phi44.Proofs.GPPS.Lifts
