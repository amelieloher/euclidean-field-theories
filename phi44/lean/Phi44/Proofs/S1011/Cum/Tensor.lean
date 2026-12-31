module

public import Phi44.Defs.S7.Reference
import Mathlib.Tactic.Ring

/-!
# Covariance factors in the fourth Wick recursion

The four-factor difference at paper line 3732 and the matrix identities
behind the column formula at lines 3594 and 3746–3748.
-/

public section

open scoped BigOperators Matrix

namespace Phi44.Proofs.Cum

/-- Change one covariance factor at a time in the fourth tensor power. -/
theorem prod_four_covariance_sub (A B G : Fin 4 → ℝ)
    (h : ∀ j, A j = B j + G j) :
    (∏ j, A j) - (∏ j, B j) =
      G 0 * B 1 * B 2 * B 3 +
      A 0 * G 1 * B 2 * B 3 +
      A 0 * A 1 * G 2 * B 3 +
      A 0 * A 1 * A 2 * G 3 := by
  simp only [Fin.prod_univ_four, h]
  ring

/-- The covariance between the field at level zero and the field at level m. -/
theorem condMean_zero_mul_cov (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N] (ν t : ℝ)
    (h : IsUnit (refCov b m N ν t).det) :
    condMean b 0 m N ν t * refCov b m N ν t =
      refCov b 0 (b ^ (m - 0) * N) ν (t / ((b : ℝ) ^ (m - 0)) ^ 2) *
        (blockAvg (b ^ (m - 0)) N)ᵀ := by
  rw [condMean, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h, Matrix.mul_one]

/-- Covariance transport of a single factor of the profile at line 3746. -/
theorem transported_column {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (J : Matrix X Y ℝ) (C : Matrix Y Y ℝ) (K : Matrix Z X ℝ) :
    (J * C * Jᵀ) * Kᵀ = J * ((K * J) * Cᵀ)ᵀ := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

end Phi44.Proofs.Cum
