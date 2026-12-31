module

public import SigmaModel.Proofs.Exp.ResidualTerms.Neumann

/-!
# Column budgets of the inverse correction (L1604, L1616)

The restricted inverse need not be symmetric. Transposing its Neumann words
reverses their order and retains the geometric column bound.
-/

public section

namespace SigmaModel.ResidualWalks

open scoped Matrix

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem RowBound.inverse_sub_transpose {q e B : ℝ} {U A : Finset I → Matrix J J ℝ}
    (hq : 1 ≤ q) (he : 0 ≤ e) (he' : e < 1)
    (hu : RowBound q (fun R => (U R)ᵀ) e) (ha : RowBound q (fun R => (A R)ᵀ) B)
    (hunit : ∀ R, IsUnit (1 + U R)) :
    RowBound q (fun R => ((1 + U R)⁻¹ * A R - A R)ᵀ) (e * B / (1 - e)) := by
  let F (k : ℕ) (R : Finset I) := (A R)ᵀ * (-(U R)ᵀ) ^ k
  have hF (k : ℕ) : RowBound q (F k) (B * e ^ k) := ha.mul hq (hu.neg.pow hq k)
  have hsum := (summable_geometric_of_lt_one he he').mul_left B
  obtain ⟨hs, _⟩ := RowBound.tsum hq F _ hsum hF
  have heq (R : Finset I) (k : ℕ) (i j : J) : ((-U R) ^ k * A R) i j = F k R j i := by
    change (((-U R) ^ k * A R)ᵀ) j i = _
    rw [Matrix.transpose_mul, Matrix.transpose_pow, Matrix.transpose_neg]
  have hs' (R : Finset I) (i j : J) : Summable fun k : ℕ => ((-U R) ^ k * A R) i j := by
    simpa only [heq] using hs R j i
  have hst := (summable_nat_add_iff 1).mpr hsum
  obtain ⟨_, htail⟩ := RowBound.tsum hq (fun k : ℕ => F (k + 1)) _ hst (fun k => hF (k + 1))
  have h (R : Finset I) (i j : J) :
      (((1 + U R)⁻¹ * A R - A R)ᵀ) i j = ∑' k : ℕ, F (k + 1) R i j := by
    rw [Matrix.transpose_apply, Matrix.sub_apply, inverse_mul_series _ _ (hunit R) (hs' R)]
    change (∑' k : ℕ, ((-U R) ^ k * A R) j i) - A R j i = _
    rw [(hs' R j i).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, add_sub_cancel_left, heq]
  intro i
  simp_rw [h]
  refine (htail i).trans_eq ?_
  simp_rw [pow_succ', ← mul_assoc]
  rw [tsum_mul_left, tsum_geometric_of_lt_one he he']
  ring

end SigmaModel.ResidualWalks
