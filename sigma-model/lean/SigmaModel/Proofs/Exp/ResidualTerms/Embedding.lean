module

public import SigmaModel.Proofs.Exp.ResidualTerms.PadInverse

/-!
# Reindexing and padding a restricted matrix (L1604, L1621)

The algebra of restricted walks embeds into the matrices on the full finite carrier.
The absent indices contribute zero to every rooted contraction.
-/

@[expose] public section

namespace SigmaModel.ResidualWalks

open Classical
open scoped Matrix

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (S : Finset J) (e : K ≃ S)

/-- Reindex onto the retained subset and pad by zero. -/
noncomputable def embed (A : Matrix K K ℝ) : Matrix J J ℝ :=
  pad S (A.submatrix e.symm e.symm)

omit [DecidableEq K] in
theorem embed_mul (A B : Matrix K K ℝ) :
    embed S e (A * B) = embed S e A * embed S e B := by
  unfold embed
  rw [← Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm, pad_mul]

omit [Fintype J] [Fintype K] [DecidableEq K] in
theorem embed_add (A B : Matrix K K ℝ) :
    embed S e (A + B) = embed S e A + embed S e B := by
  unfold embed
  have he : (A + B).submatrix e.symm e.symm =
      A.submatrix e.symm e.symm + B.submatrix e.symm e.symm := by rfl
  rw [he, pad_add]

omit [Fintype J] [Fintype K] [DecidableEq K] in
theorem embed_smul (a : ℝ) (A : Matrix K K ℝ) :
    embed S e (a • A) = a • embed S e A := by
  unfold embed
  have he : (a • A).submatrix e.symm e.symm = a • A.submatrix e.symm e.symm := by rfl
  rw [he, pad_smul]

omit [Fintype J] [Fintype K] [DecidableEq K] in
theorem embed_neg (A : Matrix K K ℝ) : embed S e (-A) = -embed S e A := by
  simpa only [neg_one_smul] using embed_smul S e (-1) A

omit [Fintype J] [Fintype K] [DecidableEq K] in
theorem embed_sub (A B : Matrix K K ℝ) :
    embed S e (A - B) = embed S e A - embed S e B := by
  simp only [sub_eq_add_neg, embed_add, embed_neg]

omit [Fintype J] [Fintype K] [DecidableEq K] in
theorem embed_transpose (A : Matrix K K ℝ) :
    embed S e Aᵀ = (embed S e A)ᵀ := by
  ext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [embed, pad, hi, hj]

theorem embed_pow_succ (A : Matrix K K ℝ) (k : ℕ) :
    embed S e (A ^ (k + 1)) = embed S e A ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ (n := k + 1), embed_mul, ih]

theorem embed_pow_mul (A B : Matrix K K ℝ) (k : ℕ) :
    embed S e (A ^ k * B) = embed S e A ^ k * embed S e B := by
  cases k with
  | zero => simp
  | succ k => rw [embed_mul, embed_pow_succ]

omit [Fintype J] [Fintype K] [DecidableEq K] in
theorem embed_eval (A : Matrix K K ℝ) (i j : K) :
    embed S e A (e i : J) (e j : J) = A i j := by
  simp [embed, pad]

omit [Fintype J] [Fintype K] [DecidableEq K] in
theorem embed_zero_left (A : Matrix K K ℝ) {i : J} (hi : i ∉ S) (j : J) :
    embed S e A i j = 0 := by simp [embed, pad, hi]

omit [Fintype J] [Fintype K] [DecidableEq K] in
theorem embed_zero_right (A : Matrix K K ℝ) {j : J} (hj : j ∉ S) (i : J) :
    embed S e A i j = 0 := by simp [embed, pad, hj]

omit [DecidableEq K] in
theorem embed_rowSum (A : Matrix K K ℝ) (i : K) :
    ∑ j, embed S e A (e i : J) j = ∑ j, A i j := by
  let f := fun j : J => embed S e A (e i : J) j
  calc
    _ = ∑ j ∈ S, f j := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro j _ hj
      exact embed_zero_right S e A hj _
    _ = ∑ j : S, f j := (Finset.sum_coe_sort S f).symm
    _ = ∑ j : K, f (e j : J) := (e.sum_comp (fun j : S => f j)).symm
    _ = _ := by simp [f, embed_eval]

omit [Fintype J] [Fintype K] [DecidableEq K] in
/-- Entry factors use the same ambient endpoint variables after reindexing. -/
theorem embed_entry_mul (A : Matrix K K ℝ) (f : J → J → ℝ) :
    embed S e (Matrix.of fun i j => A i j * f (e i) (e j)) =
      fun i j => embed S e A i j * f i j := by
  ext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [embed, pad, hi, hj, Matrix.submatrix_apply, Matrix.of_apply]

end SigmaModel.ResidualWalks
