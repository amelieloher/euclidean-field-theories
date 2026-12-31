module

public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Geometric tails for MatrixTerms (L1630–L1634)

A polynomial factor in the number of links costs a uniform constant in the
geometric tail. The first retained power of the small ratio is preserved.
-/

public section

namespace SigmaModel.ExpMatrixTerms

theorem polynomial_geometric_summable :
    Summable (fun k : ℕ => ((k : ℝ) + 3) ^ 2 * (1 / 4 : ℝ) ^ k) := by
  have hg := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2
    (r := (1 / 4 : ℝ)) (by norm_num [Real.norm_eq_abs])
  have hs := (summable_nat_add_iff 3).mpr hg
  apply (hs.mul_left (64 : ℝ)).congr
  intro k
  push_cast
  rw [pow_add]
  norm_num
  ring

theorem polynomial_geometric_tail :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℝ) (j : ℕ), 0 ≤ q → q ≤ 1 / 4 → j ≤ 2 →
      Summable (fun k : ℕ => ((k : ℝ) + j + 1) ^ 2 * q ^ (k + j + 1)) ∧
      (∑' k : ℕ, ((k : ℝ) + j + 1) ^ 2 * q ^ (k + j + 1)) ≤ C * q ^ (j + 1) := by
  let f := fun k : ℕ => ((k : ℝ) + 3) ^ 2 * (1 / 4 : ℝ) ^ k
  have hf : Summable f := polynomial_geometric_summable
  have hf₀ (k : ℕ) : 0 ≤ f k := by dsimp [f]; positivity
  refine ⟨∑' k, f k, tsum_nonneg hf₀, ?_⟩
  intro q j hq hq' hj
  let g := fun k : ℕ => ((k : ℝ) + j + 1) ^ 2 * q ^ (k + j + 1)
  have hg₀ (k : ℕ) : 0 ≤ g k := by dsimp [g]; positivity
  have hgf (k : ℕ) : g k ≤ f k * q ^ (j + 1) := by
    dsimp [g, f]
    rw [show k + j + 1 = k + (j + 1) by omega, pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (by omega : k + j + 1 ≤ k + 3)) 2)
        (pow_le_pow_left₀ hq hq' _) (pow_nonneg hq _) (by positivity))
      (pow_nonneg hq _)
  have hg := (hf.mul_right (q ^ (j + 1))).of_nonneg_of_le hg₀ hgf
  refine ⟨hg, ?_⟩
  calc
    ∑' k, g k ≤ ∑' k, f k * q ^ (j + 1) :=
      hg.tsum_le_tsum hgf (hf.mul_right _)
    _ = _ := hf.tsum_mul_right _

end SigmaModel.ExpMatrixTerms
