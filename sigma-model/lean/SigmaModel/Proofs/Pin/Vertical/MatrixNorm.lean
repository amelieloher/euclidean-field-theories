module

public import SigmaModel.Defs.Forms
public import Mathlib.Analysis.Matrix.Normed

/-! Frobenius norm estimates for the conjugation comparison of L4626–L4629. -/

public section

open scoped Matrix Matrix.Norms.Frobenius
namespace SigmaModel

/-- The squared Frobenius norm is twice the paper's squared rotation norm. -/
theorem frobenius_norm_sq_eq_two_soNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 = 2 * soNormSq A := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp_rw [Real.rpow_two]
  change (∑ i, ∑ j, |A i j| ^ (2 : ℕ)) = _
  simp only [soNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  have he : (∑ i, ∑ j, |A j i| ^ (2 : ℕ)) = ∑ i, ∑ j, A j i * A j i := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [sq_abs, pow_two]
  rw [he]
  ring

/-- A rank-one matrix has squared Frobenius norm equal to the product of the squared lengths. -/
theorem frobenius_norm_vecMulVec_sq {n m : Type*} [Fintype n] [Fintype m]
    (u : n → ℝ) (v : m → ℝ) :
    ‖Matrix.vecMulVec u v‖ ^ 2 = (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp_rw [Real.rpow_two]
  change (∑ i, ∑ j, |u i * v j| ^ (2 : ℕ)) = _
  simp only [dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [sq_abs]
  ring

/-- The conjugations of a matrix by two different factors differ by at most the
difference of the factors times their summed norms and the norm of the matrix. -/
theorem frobenius_conjugation_sub_le {n : Type*} [Fintype n]
    (A B h : Matrix n n ℝ) :
    ‖A * h * Aᵀ - B * h * Bᵀ‖ ≤ ‖A - B‖ * (‖A‖ + ‖B‖) * ‖h‖ := by
  have he : A * h * Aᵀ - B * h * Bᵀ =
      (A - B) * h * Aᵀ + B * h * (A - B)ᵀ := by
    rw [Matrix.transpose_sub, sub_mul, sub_mul, mul_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖(A - B) * h * Aᵀ‖ + ‖B * h * (A - B)ᵀ‖ := norm_add_le _ _
    _ ≤ (‖A - B‖ * ‖h‖) * ‖A‖ + (‖B‖ * ‖h‖) * ‖A - B‖ := by
      apply add_le_add
      · refine (Matrix.frobenius_norm_mul _ _).trans ?_
        rw [Matrix.frobenius_norm_transpose]
        exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      · refine (Matrix.frobenius_norm_mul _ _).trans ?_
        rw [Matrix.frobenius_norm_transpose]
        exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
    _ = _ := by ring

end SigmaModel
