module

public import KPZ.Statements.Foundations.PolynomialInterpolation
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Vandermonde interpolation for the scaled evaluations in Step 3 of the proof of Theorem 6.4
and of Lemma 6.10. -/

namespace KPZ.Foundations

public theorem expansionCoefficientInterpolation : ExpansionCoefficientInterpolation.Stmt := by
  classical
  intro k x hx
  let V := Matrix.vandermonde x
  let B := V⁻¹
  have hBV : B * V = 1 :=
    Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx))
  let C := 1 + ∑ j, ∑ i, |B j i|
  have hrow (j : Fin (k+1)) : 0 ≤ ∑ i, |B j i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B, C, by dsimp [C]; positivity, fun j => ?_, ?_⟩
  · have := Finset.single_le_sum (f := fun j => ∑ i, |B j i|)
      (fun j _ => hrow j) (Finset.mem_univ j)
    dsimp [C]
    linarith
  · intro E _ _ a h _ j
    have hexpand (i : Fin (k+1)) :
        expansionPolynomial k (h * x i) a =
          ∑ l : Fin (k+1), V i l • (h ^ (l : ℕ) • a l) := by
      rw [expansionPolynomial, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro l _
      change (h * x i) ^ (l : ℕ) • a l = x i ^ (l : ℕ) • (h ^ (l : ℕ) • a l)
      rw [mul_pow, mul_comm, mul_smul]
    calc
      _ = ∑ l : Fin (k+1), (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) j l •
          (h ^ (l : ℕ) • a l) := by
        simp [Matrix.one_apply]
      _ = ∑ i, B j i • expansionPolynomial k (h * x i) a := by
        simp only [hexpand, ← hBV, Matrix.mul_apply, Finset.sum_smul,
          Finset.smul_sum, mul_smul]
        exact Finset.sum_comm

end KPZ.Foundations
