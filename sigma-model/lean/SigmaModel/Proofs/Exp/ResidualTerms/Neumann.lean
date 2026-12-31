module

public import SigmaModel.Proofs.Exp.ResidualTerms.Series

/-!
# Residuals in inverse and insertion series (paper L1604, L1616–L1629)

Subtracting the zero-residual term in the Neumann series costs one defect.
Subtracting the ordinary insertion series costs the difference of its insertions.
-/

public section

namespace SigmaModel.ResidualWalks

open scoped Matrix

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem RowBound.neg {q a : ℝ} {F : Finset I → Matrix J J ℝ} (h : RowBound q F a) :
    RowBound q (fun R => -F R) a := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using h.smul (b := -1)

omit [DecidableEq J] in
theorem RowBound.sub {q a b : ℝ} {F G : Finset I → Matrix J J ℝ}
    (hq : 0 ≤ q) (hf : RowBound q F a) (hg : RowBound q G b) :
    RowBound q (fun R => F R - G R) (a + b) := by
  simpa only [sub_eq_add_neg] using hf.add hq hg.neg

theorem inverse_mul_series (U A : Matrix J J ℝ) (hu : IsUnit (1 + U))
    (hs : ∀ i j, Summable fun k : ℕ => ((-U) ^ k * A) i j) :
    (1 + U)⁻¹ * A = fun i j => ∑' k : ℕ, ((-U) ^ k * A) i j := by
  let H : Matrix J J ℝ := fun i j => ∑' k : ℕ, ((-U) ^ k * A) i j
  have hshift (i j : J) : ((-U) * H) i j = ∑' k : ℕ, ((-U) ^ (k + 1) * A) i j := by
    calc
      _ = ∑ l, (-U) i l * ∑' k : ℕ, ((-U) ^ k * A) l j := rfl
      _ = ∑' k : ℕ, ∑ l, (-U) i l * ((-U) ^ k * A) l j := by
        simp_rw [← tsum_mul_left]
        exact (Summable.tsum_finsetSum (fun l _ => (hs l j).mul_left _)).symm
      _ = _ := by
        apply tsum_congr
        intro k
        change ((-U) * ((-U) ^ k * A)) i j = _
        rw [← mul_assoc, ← pow_succ']
  have hH : (1 + U) * H = A := by
    ext i j
    rw [add_mul, one_mul, Matrix.add_apply]
    have hh : (U * H) i j = -(∑' k : ℕ, ((-U) ^ (k + 1) * A) i j) := by
      rw [← hshift, Matrix.neg_mul, Matrix.neg_apply, neg_neg]
    rw [hh]
    change (∑' k : ℕ, ((-U) ^ k * A) i j) + _ = _
    rw [(hs i j).tsum_eq_zero_add]
    simp
  change (1 + U)⁻¹ * A = H
  rw [← hH, Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]

/-- The inverse correction has the weighted row budget of a geometric tail. -/
theorem RowBound.inverse_sub {q e B : ℝ} {U A : Finset I → Matrix J J ℝ}
    (hq : 1 ≤ q) (he : 0 ≤ e) (he' : e < 1)
    (hu : RowBound q U e) (ha : RowBound q A B) (hunit : ∀ R, IsUnit (1 + U R)) :
    RowBound q (fun R => (1 + U R)⁻¹ * A R - A R) (e * B / (1 - e)) := by
  let F (k : ℕ) (R : Finset I) := (-U R) ^ k * A R
  have hF (k : ℕ) : RowBound q (F k) (e ^ k * B) := (hu.neg.pow hq k).mul hq ha
  have hs := (summable_geometric_of_lt_one he he').mul_right B
  obtain ⟨hsum, _⟩ := RowBound.tsum hq F _ hs hF
  have hs' := (summable_nat_add_iff 1).mpr hs
  obtain ⟨_, htail⟩ := RowBound.tsum hq (fun k : ℕ => F (k + 1)) _ hs'
    (fun k => hF (k + 1))
  have heq (R : Finset I) (i j : J) :
      ((1 + U R)⁻¹ * A R - A R) i j = ∑' k : ℕ, F (k + 1) R i j := by
    rw [Matrix.sub_apply, inverse_mul_series (U R) (A R) (hunit R) (hsum R)]
    change (∑' k : ℕ, F k R i j) - A R i j = _
    rw [(hsum R i j).tsum_eq_zero_add]
    simp [F]
  intro i
  simp_rw [heq]
  refine (htail i).trans_eq ?_
  simp_rw [pow_succ', mul_assoc e, mul_left_comm e]
  rw [tsum_mul_right, tsum_geometric_of_lt_one he he']
  ring

end SigmaModel.ResidualWalks
