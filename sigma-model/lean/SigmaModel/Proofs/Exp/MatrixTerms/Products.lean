module

public import SigmaModel.Statements.Exp.Terms
public import SigmaModel.Proofs.Exp.MatrixTerms.Words
public import SigmaModel.Proofs.Exp.MatrixTerms.Grouping

/-!
# Ordinary trace and tangent walks (L1604–L1614)

A trace with (j+1) insertions consists of (2(j+1)) alternating links.
The tangent contribution has two additional endpoint contractions and (j)
insertions.
-/

public section

namespace SigmaModel.ExpMatrixTerms

open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

@[expose] noncomputable def pairedLinks (C N : Matrix I I ℝ) :
    (j : ℕ) → Fin (2 * j) → Matrix I I ℝ
  | 0 => Fin.elim0
  | j + 1 => Fin.cons C (Fin.cons N (pairedLinks C N j))

theorem word_paired (C N : Matrix I I ℝ) (j : ℕ) :
    word (2 * j) (pairedLinks C N j) = (C * N) ^ j := by
  induction j with
  | zero => simp [word]
  | succ j ih =>
    change word (2 * j + 2) (Fin.cons C (Fin.cons N (pairedLinks C N j))) = _
    simp only [word, Fin.cons_zero, Fin.cons_succ]
    rw [ih, pow_succ', Matrix.mul_assoc]

@[expose] noncomputable def finalLinks (C N Z : Matrix I I ℝ) :
    (j : ℕ) → Fin (2 * j + 2) → Matrix I I ℝ
  | 0 => Fin.cons C (Fin.cons Z Fin.elim0)
  | j + 1 => Fin.cons C (Fin.cons N (finalLinks C N Z j))

theorem word_final (C N Z : Matrix I I ℝ) (j : ℕ) :
    word (2 * j + 2) (finalLinks C N Z j) = (C * N) ^ j * (C * Z) := by
  induction j with
  | zero => simp [finalLinks, word]
  | succ j ih =>
    simp only [finalLinks, word, Fin.cons_zero, Fin.cons_succ]
    change C * (N * word (2 * j + 2) (finalLinks C N Z j)) = _
    rw [ih]
    simp only [pow_succ', Matrix.mul_assoc]

/-- The real-valued link from an endpoint of the tangent term to a radial index. -/
@[expose] noncomputable def endpointLink {n : ℕ} (H : Matrix I I ℝ) (T : I → Sph n)
    (z : I → Amb n) : Matrix I I ℝ :=
  fun x w => inner ℝ (H x w • tang (T x : Amb n) (T w)) (z x)

theorem trace_word (C N : Matrix I I ℝ) (j : ℕ) (x : I) :
    traceTerm C N j x =
      (-1) ^ j / (2 * (j + 1)) * word (2 * (j + 1)) (pairedLinks C N (j + 1)) x x := by
  rw [word_paired]
  rfl

theorem tangent_word {n : ℕ} (b : ℝ) (H C N : Matrix I I ℝ) (T : I → Sph n)
    (z : I → Amb n) (j : ℕ) (x : I) :
    let B := endpointLink H T z
    tangentTerm b H C N T z j x =
      -(b / 2) * ∑ y, word (2 * j + 3) (Fin.cons B (finalLinks C (-N) Bᵀ j)) x y := by
  dsimp only
  let B := endpointLink H T z
  have hw : word (2 * j + 3) (Fin.cons B (finalLinks C (-N) Bᵀ j)) =
      B * (((-(C * N)) ^ j * C) * Bᵀ) := by
    rw [word, Fin.cons_zero]
    simp only [Fin.cons_succ, word_final, Matrix.mul_neg, Matrix.mul_assoc]
  rw [hw]
  unfold tangentTerm
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro w' _
  simp only [B, endpointLink]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [Fintype I] [DecidableEq I] in
/-- Restricting vertex indices commutes with the alternating family of links. -/
theorem pairedLinks_submatrix {J : Type} (C N : Matrix I I ℝ) (f : J → I) (j : ℕ)
    (i : Fin (2 * j)) :
    pairedLinks (C.submatrix f f) (N.submatrix f f) j i =
      (pairedLinks C N j i).submatrix f f := by
  induction j with
  | zero => exact i.elim0
  | succ j ih =>
    refine Fin.cases ?_ (fun i => Fin.cases ?_ ?_ i) i
    · rfl
    · rfl
    · intro l
      exact ih l

omit [Fintype I] [DecidableEq I] in
/-- The final pair of links also commutes with restriction. -/
theorem finalLinks_submatrix {J : Type} (C N Z : Matrix I I ℝ) (f : J → I) (j : ℕ)
    (i : Fin (2 * j + 2)) :
    finalLinks (C.submatrix f f) (N.submatrix f f) (Z.submatrix f f) j i =
      (finalLinks C N Z j i).submatrix f f := by
  induction j with
  | zero => fin_cases i <;> rfl
  | succ j ih =>
    refine Fin.cases ?_ (fun i => Fin.cases ?_ ?_ i) i
    · rfl
    · rfl
    · intro l
      exact ih l

end SigmaModel.ExpMatrixTerms
