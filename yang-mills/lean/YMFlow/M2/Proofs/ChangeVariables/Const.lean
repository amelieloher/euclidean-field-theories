module

public import YMFlow.M2.Proofs.ChangeVariables.FactorA
public import YMFlow.M2.Proofs.ChangeVariables.Inv

/-!
# l.changevariables: the constant factors `C₂` and `S`

`C₂(a,ψ,B) = (Ia + M_𝒯ψ, B)` and `S_s(A,B) = (A, sB)` are constant `t`-kernels (`cst`) of block matrices; their
inverses are `(A,B) ↦ (I*A, L_𝒯A, B)` (the tree identities of `Tree`) and `S_{1/s}`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ChangeVariables

open YMFlow

variable {N : ℕ}

theorem blk_one' {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] :
    (1 : Matrix (ι ⊕ ι') (ι ⊕ ι') ℝ) = Matrix.fromRows (Matrix.fromCols 1 0) (Matrix.fromCols 0 1) := by
  rw [Matrix.fromRows_fromCols_eq_fromBlocks, Matrix.fromBlocks_one]

theorem mfromCols_add {ι κ κ' : Type} (A C : Matrix ι κ ℝ) (B D : Matrix ι κ' ℝ) :
    Matrix.fromCols A B + Matrix.fromCols C D = Matrix.fromCols (A + C) (B + D) := by
  ext i (j | j) <;> simp

/-- The matrix of `C₂`. -/
@[expose] def MC (b N : ℕ) : Matrix (CellIdx b N ⊕ CellIdx 1 N) (FreeIdx b N ⊕ (IntIdx b N ⊕ CellIdx 1 N)) ℝ :=
  Matrix.fromRows (Matrix.fromCols (I0 b N) (Matrix.fromCols (Mi b N) 0))
    (Matrix.fromCols 0 (Matrix.fromCols 0 1))

/-- The matrix of `C₂⁻¹`. -/
@[expose] def MCi (b N : ℕ) : Matrix (FreeIdx b N ⊕ (IntIdx b N ⊕ CellIdx 1 N)) (CellIdx b N ⊕ CellIdx 1 N) ℝ :=
  Matrix.fromRows (Matrix.fromCols (I0 b N).transpose 0)
    (Matrix.fromRows (Matrix.fromCols (Lmat b N) 0) (Matrix.fromCols 0 1))

/-- The matrix of `S_s`. -/
@[expose] def MS (b N : ℕ) (s : ℝ) : Matrix (CellIdx b N ⊕ CellIdx 1 N) (CellIdx b N ⊕ CellIdx 1 N) ℝ :=
  Matrix.fromRows (Matrix.fromCols 1 0) (Matrix.fromCols 0 (s • 1))

theorem MC_mul_MCi (b N : ℕ) : MC b N * MCi b N = 1 := by
  simp only [MC, MCi, Matrix.fromRows_mul, Matrix.fromCols_mul_fromRows, Matrix.mul_fromCols, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add]
  rw [blk_one', mfromCols_add, Mi_mul_Lmat, I0_mul_I0t, add_zero]

theorem MCi_mul_MC (b N : ℕ) : MCi b N * MC b N = 1 := by
  simp only [MC, MCi, Matrix.fromRows_mul, Matrix.fromCols_mul_fromRows, Matrix.mul_fromCols, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add]
  rw [blk_one', blk_one', I0t_mul_I0, I0t_mul_Mi, Lmat_mul_I0, Lmat_mul_Mi, Matrix.fromCols_zero]
  congr 1
  ext (i | i) (j | j | j) <;> simp [Matrix.one_apply]

theorem MS_mul_MS {b N : ℕ} {s s' : ℝ} (h : s * s' = 1) : MS b N s * MS b N s' = 1 := by
  simp only [MS, Matrix.fromRows_mul, Matrix.fromCols_mul_fromRows, Matrix.mul_fromCols, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add]
  rw [blk_one', Matrix.smul_mul, Matrix.one_mul, smul_smul, h, one_smul]

theorem cA2_eq (b N : ℕ) : cA2 b N = cst (MC b N) := by
  funext n y y'
  by_cases hn : n = 0 ∧ y = y' <;>
    ext (i | i) (j | j | j) <;> simp [cA2, MC, injI_eq, cst, TKernel.fromRows, TKernel.fromCols, TKernel.one, hn]

theorem sA4_eq (b N : ℕ) (s : ℝ) : sA4 b N s = cst (MS b N s) := by
  funext n y y'
  by_cases hn : n = 0 ∧ y = y' <;>
    ext (i | i) (j | j) <;> simp [sA4, MS, cst, TKernel.fromRows, TKernel.fromCols, TKernel.one, hn]

end YMFlow.M2.Proofs.ChangeVariables
