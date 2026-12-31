module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tail bound for a sum of negative powers
A general lemma for the sum of `b_j^(-5/4)` in p.grad.product (P2:L3491):
`∑_{k<i} (m+k+1)^(-(1+p)) ≤ m^(-p)/p`, uniformly in the number of terms.
-/

public section

namespace SigmaModel

/-- One step of the integral comparison for `t^(-(1+p))`. -/
private theorem rpow_neg_one_add_le_diff {p u : ℝ} (hp : 0 < p) (hu : 0 < u) :
    (u + 1) ^ (-(1 + p)) ≤ (u ^ (-p) - (u + 1) ^ (-p)) / p := by
  have hv : 0 < u + 1 := by linarith
  have hratio : 0 < u / (u + 1) := div_pos hu hv
  have hlog : Real.log (u / (u + 1)) ≤ -(1 / (u + 1)) := by
    have h := Real.log_le_sub_one_of_pos hratio
    have he : u / (u + 1) - 1 = -(1 / (u + 1)) := by
      field_simp
      ring
    linarith
  have hpow : 1 + p / (u + 1) ≤ (u / (u + 1)) ^ (-p) := by
    rw [Real.rpow_def_of_pos hratio]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h := mul_le_mul_of_nonneg_left hlog hp.le
    have he : p * -(1 / (u + 1)) = -(p / (u + 1)) := by ring
    linarith
  have hsplit : u ^ (-p) = (u / (u + 1)) ^ (-p) * (u + 1) ^ (-p) := by
    rw [← Real.mul_rpow hratio.le hv.le, div_mul_cancel₀ u hv.ne']
  have hone : (u + 1) ^ (-(1 + p)) = (u + 1) ^ (-p) / (u + 1) := by
    rw [neg_add_rev, ← sub_eq_add_neg, Real.rpow_sub_one hv.ne']
  have h := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hv.le (-p))
  rw [← hsplit] at h
  rw [le_div_iff₀ hp, hone]
  have he : (u + 1) ^ (-p) / (u + 1) * p = (1 + p / (u + 1)) * (u + 1) ^ (-p) - (u + 1) ^ (-p) := by
    ring
  linarith

/-- The tail of a convergent power series, by comparison with the integral. -/
theorem sum_range_add_rpow_neg_le {p m : ℝ} (hp : 0 < p) (hm : 0 < m) (i : ℕ) :
    ∑ k ∈ Finset.range i, (m + (k + 1 : ℕ)) ^ (-(1 + p)) ≤ m ^ (-p) / p := by
  have hsharp : ∀ i : ℕ, ∑ k ∈ Finset.range i, (m + (k + 1 : ℕ)) ^ (-(1 + p)) ≤
      (m ^ (-p) - (m + (i : ℕ)) ^ (-p)) / p := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h := rpow_neg_one_add_le_diff (u := m + (i : ℕ)) hp (by positivity)
      have he : m + ((i + 1 : ℕ) : ℝ) = m + (i : ℕ) + 1 := by push_cast; ring
      rw [Finset.sum_range_succ, he]
      refine (add_le_add ih h).trans (le_of_eq ?_)
      ring
  refine (hsharp i).trans (div_le_div_of_nonneg_right ?_ hp.le)
  have : 0 ≤ (m + (i : ℕ)) ^ (-p) := Real.rpow_nonneg (by positivity) _
  linarith

end SigmaModel
