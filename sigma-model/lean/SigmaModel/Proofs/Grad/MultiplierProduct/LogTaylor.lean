module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Second order Taylor bound of the logarithm
A general lemma for the expansions of `log (b_j / b_{j+1})` and `log (A_j / L²)` in
p.grad.product (P2:L3487–3491).
-/

public section

namespace SigmaModel

/-- `log (1 + x) = x + O(x²)` for `|x| ≤ 1/2`, with constant two. -/
theorem abs_log_one_add_sub_self_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, sub_neg_eq_add,
    abs_neg] at h
  rw [neg_add_eq_sub] at h
  refine h.trans ?_
  rw [show (1 : ℕ) + 1 = 2 from rfl, sq_abs, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg x]

end SigmaModel
