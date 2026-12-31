module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Real.Basic
public import YMFlow.Lib.Laplace.RY1

/-!
# Determinant identities of the gauge fixing

Matrices with the columns `G ⊕ F` (gauge labels and free coordinates) acting into `E` (all field labels), with
their determinant read through an equivalence `e : E ≃ G ⊕ F` (`dt`).

* `det_slice`: if `Q O₁ = O₂ R` and `Q L = O₂ Y + j D`, then `det Q · dt[O₁|L] = dt[O₂|j] · det R · det D`
  (the Jacobian of the tree gauge fixing, B:21-27).
* `det_kgauge`: if `k L = 0`, then `det X · dt[𝒟|L] = det(k𝒟) · det(LᵀL)` with `X = [k; Lᵀ]` (B:25).
* `det_gram`: `det(MᵀM) = det(M)²` for a square matrix whose rows are labelled by another type.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Laplace (dt)

open Matrix

variable {E G F C : Type} [Fintype E] [Fintype G] [Fintype F] [Fintype C] [DecidableEq E] [DecidableEq G]
  [DecidableEq F] [DecidableEq C]

omit [Fintype G] [Fintype F] [DecidableEq G] [DecidableEq F] in
theorem dt_mul_left (e : E ≃ G ⊕ F) (Q : Matrix E E ℝ) (M : Matrix E (G ⊕ F) ℝ) :
    dt e (Q * M) = Q.det * dt e M := by
  unfold dt
  rw [← det_mul]
  congr 1

theorem dt_mul_right (e : E ≃ G ⊕ F) (M : Matrix E (G ⊕ F) ℝ) (B : Matrix (G ⊕ F) (G ⊕ F) ℝ) :
    dt e (M * B) = dt e M * B.det := by
  unfold dt
  rw [submatrix_mul M B id e e e.bijective, det_mul, det_submatrix_equiv_self]

/-- **The determinant identity of the gauge fixing.** -/
theorem det_slice (e : E ≃ G ⊕ F) {Q : Matrix E E ℝ} {O₁ O₂ : Matrix E G ℝ} {L j : Matrix E F ℝ}
    {R : Matrix G G ℝ} {Y : Matrix G F ℝ} {D : Matrix F F ℝ} (h1 : Q * O₁ = O₂ * R)
    (h2 : Q * L = O₂ * Y + j * D) :
    Q.det * dt e (fromCols O₁ L) = dt e (fromCols O₂ j) * R.det * D.det := by
  rw [← dt_mul_left, mul_fromCols, h1, h2]
  have : fromCols (O₂ * R) (O₂ * Y + j * D) = fromCols O₂ j * fromBlocks R Y 0 D := by
    rw [fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero]
  rw [this, dt_mul_right, det_fromBlocks_zero₂₁, mul_assoc]

/-- The rows `[k; Lᵀ]`, read through `σ : I ≃ C` and `e`. -/
def rowsK {I : Type} (e : E ≃ I ⊕ F) (σ : I ≃ C) (k : Matrix C E ℝ) (L : Matrix E F ℝ) : Matrix E E ℝ :=
  (fromRows k Lᵀ).submatrix (Sum.map σ id ∘ e) id

omit [Fintype C] [DecidableEq C] in
/-- **The determinant identity of `𝔨_*`.** -/
theorem det_kgauge {I : Type} [Fintype I] [DecidableEq I] (e : E ≃ I ⊕ F) (σ : I ≃ C) (k : Matrix C E ℝ)
    (D : Matrix E I ℝ) (L : Matrix E F ℝ) (hkL : k * L = 0) :
    (rowsK e σ k L).det * dt e (fromCols D L) = ((k * D).submatrix σ id).det * (Lᵀ * L).det := by
  unfold rowsK dt
  rw [← det_mul, ← submatrix_mul _ _ _ id _ Function.bijective_id, fromRows_mul_fromCols, hkL]
  have h : (fromBlocks (k * D) 0 (Lᵀ * D) (Lᵀ * L)).submatrix (Sum.map σ id ∘ e) e =
      (fromBlocks ((k * D).submatrix σ id) 0 (Lᵀ * D) (Lᵀ * L)).submatrix e e := by
    ext a b
    rcases ha : e a with i | f <;> rcases hb : e b with i' | f' <;>
      simp [ha, hb, fromBlocks]
  rw [h, det_submatrix_equiv_self, det_fromBlocks_zero₁₂]

omit [DecidableEq C] in
/-- `det(MᵀM) = det(M)²` for a square matrix whose rows are labelled through `σ`. -/
theorem det_gram {I : Type} [Fintype I] [DecidableEq I] (σ : I ≃ C) (M : Matrix C I ℝ) :
    (Mᵀ * M).det = (M.submatrix σ id).det ^ 2 := by
  have : Mᵀ * M = (M.submatrix σ id)ᵀ * M.submatrix σ id := by
    rw [transpose_submatrix, ← submatrix_mul _ _ _ σ _ σ.bijective]
    simp
  rw [this, det_mul, det_transpose, sq]

end YMFlow.M3.Proofs.VacuumGraphs
