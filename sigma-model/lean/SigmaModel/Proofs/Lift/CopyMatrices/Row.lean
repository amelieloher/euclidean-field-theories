module

public import SigmaModel.Statements.Lift.Copy

/-!
# Finite covariant row majorants

The multiplication and addition of deterministic majorants used in L4158–L4164.
-/

@[expose] public section

namespace SigmaModel.LiftCopyProof

open scoped Matrix

noncomputable section

/-- A nonnegative finite kernel with a row budget, invariant under paired permutations. -/
structure RowBound {Z A B : Type} [Fintype B]
    (a : Z → A ≃ A) (b : Z → B ≃ B) (r : ℝ) where
  val : A → B → ℝ
  nonneg : ∀ x y, 0 ≤ val x y
  row : ∀ x, ∑ y, val x y ≤ r
  cov : ∀ z x y, val (a z x) (b z y) = val x y

namespace RowBound

variable {Z A B D : Type} [Fintype B] [Fintype D]
  {a : Z → A ≃ A} {b : Z → B ≃ B} {d : Z → D ≃ D} {r s : ℝ}

/-- Composition preserves covariance and multiplies row budgets. -/
def mul (K : RowBound a b r) (M : RowBound b d s) (hs : 0 ≤ s) :
    RowBound a d (r * s) where
  val x y := ∑ u, K.val x u * M.val u y
  nonneg x y := Finset.sum_nonneg fun u _ => mul_nonneg (K.nonneg x u) (M.nonneg u y)
  row x := by
    calc
      (∑ y, ∑ u, K.val x u * M.val u y) =
          ∑ u, K.val x u * ∑ y, M.val u y := by
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum]
      _ ≤ ∑ u, K.val x u * s :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (M.row u) (K.nonneg x u)
      _ ≤ r * s := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (K.row x) hs
  cov z x y := by
    rw [← (b z).sum_comp]
    simp only [K.cov, M.cov]

/-- Addition preserves covariance and adds row budgets. -/
def add (K : RowBound a b r) (M : RowBound a b s) : RowBound a b (r + s) where
  val x y := K.val x y + M.val x y
  nonneg x y := add_nonneg (K.nonneg x y) (M.nonneg x y)
  row x := by rw [Finset.sum_add_distrib]; exact add_le_add (K.row x) (M.row x)
  cov z x y := by rw [K.cov, M.cov]

/-- Enlarging a row budget preserves the majorant. -/
def weaken (K : RowBound a b r) (hrs : r ≤ s) : RowBound a b s where
  val := K.val
  nonneg := K.nonneg
  row x := (K.row x).trans hrs
  cov := K.cov

end RowBound
end
end SigmaModel.LiftCopyProof
