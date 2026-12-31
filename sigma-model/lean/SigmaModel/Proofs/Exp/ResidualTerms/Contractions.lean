module

public import SigmaModel.Statements.Exp.Terms

/-!
# Matrix forms of the residual contractions (L1610–L1616)

The tangent term is a single product with one tangent matrix at either end.
This form exposes the distinguished residual when the ordinary term is subtracted.
-/

@[expose] public section

namespace SigmaModel.ResidualWalks

open scoped Matrix

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}

/-- The first endpoint in the tangent contraction, including its angle or mean. -/
noncomputable def tangentEntry (H : Matrix J J ℝ) (T : J → Sph n) (z : J → Amb n) :
    Matrix J J ℝ :=
  fun x w => inner ℝ (H x w • tang (T x : Amb n) (T w)) (z x)

/-- The endpoint factors can be treated as ordinary matrix factors before summing. -/
theorem tangentTerm_matrix (b : ℝ) (H C N : Matrix J J ℝ) (T : J → Sph n) (z : J → Amb n)
    (k : ℕ) (x : J) :
    tangentTerm b H C N T z k x =
      -(b / 2) * ∑ y,
        (tangentEntry H T z * (((-(C * N)) ^ k) * C) * (tangentEntry H T z)ᵀ) x y := by
  unfold tangentTerm
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  let D := tangentEntry H T z
  let B := (-(C * N)) ^ k * C
  change ∑ w, ∑ w', B w w' * D x w * D y w' = (D * B * Dᵀ) x y
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro w' _
  ring

/-- The direct angle term is linear in the precision correction. -/
noncomputable def directEntry (H : Matrix J J ℝ) (z : J → Amb n) : Matrix J J ℝ :=
  fun x y => H x y * inner ℝ (z x) (z y)

end SigmaModel.ResidualWalks
