module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Scalar summation of the fourth Wick recursion

The summation by parts in Lemma 11.7, paper lines 3738–3748.
-/

public section

open scoped BigOperators

namespace Phi44.Proofs.Cum

/-- Summing a transported recursion with its leading forcing separated. -/
theorem sum_transported_recursion (d q I e : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, d i - d (i + 1) = -6 * q i * (I i - I (i + 1)) + e i) :
    d 0 + 6 * q 0 * I 0 =
      d n + 6 * q n * I n +
        ∑ i ∈ Finset.range n, (e i - 6 * (q (i + 1) - q i) * I (i + 1)) := by
  have ht : ∀ i < n,
      (d i + 6 * q i * I i) - (d (i + 1) + 6 * q (i + 1) * I (i + 1)) =
        e i - 6 * (q (i + 1) - q i) * I (i + 1) := by
    intro i hi
    calc
      _ = (d i - d (i + 1)) + (6 * q i * I i - 6 * q (i + 1) * I (i + 1)) := by
        ring
      _ = _ := by rw [h i hi]; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc
      _ = d n + 6 * q n * I n +
          ∑ i ∈ Finset.range n, (e i - 6 * (q (i + 1) - q i) * I (i + 1)) :=
        ih (fun i hi => h i (Nat.lt_succ_of_lt hi)) (fun i hi => ht i (Nat.lt_succ_of_lt hi))
      _ = _ := by
        have hn := ht n (Nat.lt_succ_self n)
        rw [← hn]
        ring

end Phi44.Proofs.Cum
