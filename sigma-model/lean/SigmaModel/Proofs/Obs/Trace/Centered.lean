module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel

/-! Centering the block-square identity of L899-L913. -/

public section

open scoped Matrix

namespace SigmaModel.ObsTrace

/-- A covariance square for the mean-zero inverse. The final factor removes the constant
mode of the coarse inverse. -/
theorem centered_step {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (K C G R : Matrix X X ℝ) (K' G' J' : Matrix Y Y ℝ)
    (Q : Matrix Y X ℝ) (P : Matrix X Y ℝ)
    (hGK : G * K = R) (hGR : G * R = G)
    (hKC : K * C = 1 - Qᵀ * Pᵀ) (hKP : K * P = Qᵀ * K')
    (hK'G' : K' * G' = 1 - J') (hJ : J' * Pᵀ * R = 0) :
    R * (C + P * G' * Pᵀ) * R = G := by
  calc
    _ = G * (K * C + (K * P) * G' * Pᵀ) * R := by
      rw [← hGK]
      simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = G * ((1 - Qᵀ * Pᵀ) + Qᵀ * (1 - J') * Pᵀ) * R := by
      rw [hKC, hKP, Matrix.mul_assoc Qᵀ K' G', hK'G']
    _ = G * R - (G * Qᵀ) * (J' * Pᵀ * R) := by
      have he : (1 - Qᵀ * Pᵀ) + Qᵀ * (1 - J') * Pᵀ = 1 - Qᵀ * J' * Pᵀ := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
        abel
      rw [he, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    _ = G := by rw [hJ, Matrix.mul_zero, sub_zero, hGR]

/-- A rectangular read of mass one annihilates coarse constants after centering. -/
theorem projected_read {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (P : Matrix X Y ℝ) (J : Matrix X X ℝ) (J' : Matrix Y Y ℝ)
    (hJ : ∀ x y, J x y = (Fintype.card X : ℝ)⁻¹)
    (hJ' : ∀ x y, J' x y = (Fintype.card Y : ℝ)⁻¹)
    (hP : ∀ x, ∑ y, P x y = 1) :
    (1 - J) * P * J' = 0 := by
  ext x y
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc]
  have h (i : X) (j : Y) : (P * J') i j = (Fintype.card Y : ℝ)⁻¹ := by
    simp_rw [Matrix.mul_apply, hJ', ← Finset.sum_mul, hP, one_mul]
  change (P * J') x y - (J * (P * J')) x y = 0
  have hsum : (J * (P * J')) x y = ∑ z, J x z * (P * J') z y := Matrix.mul_apply
  rw [hsum]
  simp only [h, hJ]
  have hX : (Fintype.card X : ℝ) ≠ 0 := by
    have : Nonempty X := ⟨x⟩
    exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hX, one_mul, sub_self]

end SigmaModel.ObsTrace
