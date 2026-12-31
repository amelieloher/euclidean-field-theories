module

public import Phi44.Proofs.S1011.Cum.Recursion
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Summing bounds for the transported Wick recursion

The geometric estimate used in Lemma 11.7, paper lines 3740–3748.
-/

public section

open scoped BigOperators

namespace Phi44.Proofs.Cum

private theorem sum_half_pow_bound (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i) ≤ 2 := by
  have he (k : ℕ) : (∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i) + 2 * (1 / 2 : ℝ) ^ k = 2 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith only [ih]
  linarith only [he n, show 0 ≤ (1 / 2 : ℝ) ^ n by positivity]

/-- The transported forcing errors and the increments of the quartic coefficient
are summable with a constant uniform in the number of levels. -/
theorem transported_recursion_bound (d q I e : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, d i - d (i + 1) = -6 * q i * (I i - I (i + 1)) + e i)
    {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (he : ∀ i < n, |e i| ≤ A * (1 / 2 : ℝ) ^ i)
    (hq : ∀ i < n, |q (i + 1) - q i| ≤ B)
    (hI : ∀ i < n, |I (i + 1)| ≤ D * (1 / 2 : ℝ) ^ i) :
    |d 0 + 6 * q 0 * I 0| ≤ |d n| + 6 * |q n| * |I n| + 2 * (A + 6 * B * D) := by
  rw [sum_transported_recursion d q I e n h]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num)]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range n, (A + 6 * B * D) * (1 / 2 : ℝ) ^ i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hin := Finset.mem_range.mp hi
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num)]
        calc
          _ ≤ A * (1 / 2 : ℝ) ^ i + 6 * B * (D * (1 / 2 : ℝ) ^ i) := by
            gcongr
            · exact he i hin
            · exact hq i hin
            · exact hI i hin
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_comm 2]
        exact mul_le_mul_of_nonneg_left (sum_half_pow_bound n) (by positivity)

end Phi44.Proofs.Cum
