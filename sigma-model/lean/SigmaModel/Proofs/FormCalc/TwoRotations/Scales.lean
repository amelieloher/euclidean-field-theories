module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt

/-!
# The scale telescoping estimate for separated labels
For TwoRotations and RotationScore (L4842–L4847, L5935–L5938).
-/

public section

namespace SigmaModel.FormCalc.TwoRotations

/-- A finite telescoping estimate with one residual pairing at each scale.
The residual bounds are relative to the common energy of the test. -/
theorem scale_sum {L e a b : ℝ} (hL : 1 ≤ L) (he : 0 ≤ e)
    (F : ℝ) (P A B : ℕ → ℝ)
    (hA : ∀ m, 0 ≤ A m) (hB : ∀ m, 0 ≤ B m)
    (h0 : |P 0| ≤ A 0 * B 0 * e)
    (hstep : ∀ m, |P (m + 1) - P m| ≤
      2 * (1 + L) * (L ^ (m + 1))⁻¹ * (A (m + 1) * B (m + 1)) * e)
    (htail : ∀ N, |F - P N| ≤ (L ^ N)⁻¹ * (a * b) * e)
    (N : ℕ) :
    |F| ≤ (2 * (1 + L) * ∑ m ∈ Finset.range (N + 1),
      (L ^ m)⁻¹ * (A m * B m) + (L ^ N)⁻¹ * (a * b)) * e := by
  have hC : 0 ≤ 2 * (1 + L) := by linarith
  have hP : ∀ n, |P n| ≤
      2 * (1 + L) * (∑ m ∈ Finset.range (n + 1),
        (L ^ m)⁻¹ * (A m * B m)) * e := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
        inv_one, one_mul]
      calc
        |P 0| ≤ A 0 * B 0 * e := h0
        _ ≤ 2 * (1 + L) * (A 0 * B 0) * e := by
          apply mul_le_mul_of_nonneg_right _ he
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * (1 + L) by linarith)
              (mul_nonneg (hA 0) (hB 0))
    | succ m ih =>
      have ht : |P (m + 1)| ≤ |P (m + 1) - P m| + |P m| := by
        simpa only [sub_add_cancel] using abs_add_le (P (m + 1) - P m) (P m)
      rw [Finset.sum_range_succ]
      calc
        _ ≤ |P (m + 1) - P m| + |P m| := ht
        _ ≤ _ := add_le_add (hstep m) ih
        _ = _ := by ring
  have ht : |F| ≤ |F - P N| + |P N| := by
    simpa only [sub_add_cancel] using abs_add_le (F - P N) (P N)
  calc
    _ ≤ _ := ht
    _ ≤ _ := add_le_add (htail N) (hP N)
    _ = _ := by ring

end SigmaModel.FormCalc.TwoRotations
