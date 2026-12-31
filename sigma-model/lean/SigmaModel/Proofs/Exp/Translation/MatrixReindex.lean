module

public import SigmaModel.Defs.Exp.Terms
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Matrix reindexing for WeightTranslation (L1157–L1194, L1460–L1461, L1752). -/

public section

open scoped Matrix

namespace SigmaModel.ExpTranslation

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The usual pullback of a square matrix along an equivalence of indices. -/
abbrev pullMatrix (e : I ≃ J) : Matrix J J ℝ ≃+* Matrix I I ℝ :=
  Matrix.reindexRingEquiv ℝ e.symm

omit [DecidableEq I] [DecidableEq J] in
@[simp] theorem pullMatrix_apply (e : I ≃ J) (A : Matrix J J ℝ) (i j : I) :
    pullMatrix e A i j = A (e i) (e j) := rfl

theorem pullMatrix_inv (e : I ≃ J) (A : Matrix J J ℝ) :
    pullMatrix e A⁻¹ = (pullMatrix e A)⁻¹ :=
  (Matrix.inv_submatrix_equiv A e e).symm

theorem traceTerm_reindex (e : I ≃ J) (C N : Matrix J J ℝ) (j : ℕ) (x : I) :
    traceTerm (pullMatrix e C) (pullMatrix e N) j x = traceTerm C N j (e x) := by
  simp only [traceTerm, ← map_mul, ← map_pow, pullMatrix_apply]

omit [DecidableEq I] [DecidableEq J] in
theorem chordMat_reindex {n : ℕ} (e : I ≃ J) (A : Matrix J J ℝ) (T : Config J n) :
    chordMat (pullMatrix e A) (T ∘ e) = pullMatrix e (chordMat A T) := by
  ext i j
  rfl

theorem tangentTerm_reindex {n : ℕ} (e : I ≃ J) (b : ℝ) (A C N : Matrix J J ℝ)
    (T : Config J n) (z : J → Amb n) (j : ℕ) (x : I) :
    tangentTerm b (pullMatrix e A) (pullMatrix e C) (pullMatrix e N) (T ∘ e) (z ∘ e) j x =
      tangentTerm b A C N T z j (e x) := by
  simp only [tangentTerm, ← map_mul, ← map_neg, ← map_pow, pullMatrix_apply,
    Function.comp_apply]
  congr 1
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro w _
  rw [← e.sum_comp]

end SigmaModel.ExpTranslation
