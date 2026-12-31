module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The rough comparison coefficient

The geometric sum in Lemma 11.7, paper lines 3704–3708.
-/

public section

open scoped BigOperators

namespace Phi44.Proofs.Cum

theorem rough_comparison_coefficient (m i : ℕ) (a : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j ∈ Finset.Ico i (2 * m), a j ≤ B) :
    (∑ j ∈ Finset.Ico i (2 * m), (1 / 2 : ℝ) ^ (j - i) * a j) +
      (1 / 2 : ℝ) ^ (2 * m - i) ≤ 2 * B + (1 / 2 : ℝ) ^ (2 * m - i) := by
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ ∑ j ∈ Finset.Ico i (2 * m), (1 / 2 : ℝ) ^ (j - i) * B :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j hj) (by positivity)
    _ = (∑ j ∈ Finset.Ico i (2 * m), (1 / 2 : ℝ) ^ (j - i)) * B := by rw [Finset.sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hB
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel_left]
      calc
        _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _ (fun j _ => by positivity)
        _ = _ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

end Phi44.Proofs.Cum
