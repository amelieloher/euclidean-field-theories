module

public import SigmaModel.Proofs.Exp.ResidualTerms.MatrixBudget

/-!
# Zero padding restricted matrices (L1598–L1604, L1621)

All restrictions in the inclusion-exclusion can be regarded as matrices on one
fixed finite set, with entries zero at an absent endpoint.
-/

@[expose] public section

namespace SigmaModel.ResidualWalks

open Classical
open scoped Matrix

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Extend by zero outside the specified rows and columns. -/
noncomputable def pad (S : Finset J) (A : Matrix S S ℝ) : Matrix J J ℝ :=
  fun i j => if hi : i ∈ S then if hj : j ∈ S then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

omit [Fintype J] in
theorem pad_apply_mem (S : Finset J) (A : Matrix S S ℝ) {i j : J}
    (hi : i ∈ S) (hj : j ∈ S) : pad S A i j = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [pad, hi, hj]

omit [Fintype J] in
theorem pad_add (S : Finset J) (A B : Matrix S S ℝ) :
    pad S (A + B) = pad S A + pad S B := by
  ext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [pad, hi, hj]

omit [Fintype J] in
theorem pad_smul (S : Finset J) (a : ℝ) (A : Matrix S S ℝ) :
    pad S (a • A) = a • pad S A := by
  ext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [pad, hi, hj]

theorem pad_mul (S : Finset J) (A B : Matrix S S ℝ) :
    pad S (A * B) = pad S A * pad S B := by
  ext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · rw [pad_apply_mem S _ hi hj, Matrix.mul_apply, Matrix.mul_apply]
    let f : J → ℝ := fun k => pad S A i k * pad S B k j
    have hs : ∑ k : S, f k = ∑ k ∈ S, f k := Finset.sum_coe_sort S f
    calc
      _ = ∑ k : S, f k := by
        apply Finset.sum_congr rfl
        intro k _
        simp [f, pad, hi, hj, k.property]
      _ = ∑ k ∈ S, f k := hs
      _ = ∑ k ∈ Finset.univ.filter (· ∈ S), f k := by
        congr 1
        ext k
        simp
      _ = ∑ k, pad S A i k * pad S B k j := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k ∈ S <;> simp [f, pad, hi, hj, hk]
  · simp [pad, hi, hj, Matrix.mul_apply]
  · simp [pad, hi, hj, Matrix.mul_apply]
  · simp [pad, hi, hj, Matrix.mul_apply]

theorem masked_eq_pad {I : Type*} [DecidableEq I] (block : J → I)
    (A : Matrix J J ℝ) (R : Finset I) :
    masked block A R =
      let S := Finset.univ.filter fun i : J => block i ∈ R
      pad S (A.submatrix Subtype.val Subtype.val) := by
  ext i j
  simp [masked, pad, Finset.insert_subset_iff]
  by_cases hi : block i ∈ R <;> by_cases hj : block j ∈ R <;> simp [hi, hj]

end SigmaModel.ResidualWalks
