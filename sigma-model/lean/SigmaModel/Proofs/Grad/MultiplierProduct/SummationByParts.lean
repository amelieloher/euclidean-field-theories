module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Group.Real

/-!
# Summation by parts from bounded prefix sums
A general lemma for the replacement of `(n-2) c_j⁰` by `γ` in p.grad.product
(P2:L3478, L3487): bounded prefix sums of `d` and bounded variation of the weight.
-/

public section

open scoped BigOperators

namespace SigmaModel

/-- Abel's identity on an interval, with the prefix sums starting at zero. -/
theorem sum_Ico_mul_eq_prefix_sub (d w : ℕ → ℝ) {l i : ℕ} (hli : l ≤ i) :
    ∑ j ∈ Finset.Ico l i, d j * w j =
      (∑ k ∈ Finset.range i, d k) * w i - (∑ k ∈ Finset.range l, d k) * w l -
        ∑ j ∈ Finset.Ico l i, (∑ k ∈ Finset.range (j + 1), d k) * (w (j + 1) - w j) := by
  induction i, hli using Nat.le_induction with
  | base => simp
  | succ i hli ih =>
    rw [Finset.sum_Ico_succ_top hli, Finset.sum_Ico_succ_top hli, ih, Finset.sum_range_succ]
    ring

/-- An interval sum of `d * w` when all prefix sums of `d` are at most `M`. -/
theorem abs_sum_Ico_mul_le_of_prefix (d w : ℕ → ℝ) {J l i : ℕ} {M : ℝ}
    (hd : ∀ k ≤ J, |∑ j ∈ Finset.range k, d j| ≤ M) (hli : l ≤ i) (hi : i ≤ J) :
    |∑ j ∈ Finset.Ico l i, d j * w j| ≤
      M * (|w i| + |w l| + ∑ j ∈ Finset.Ico l i, |w (j + 1) - w j|) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hd 0 (Nat.zero_le _))
  have hprod : ∀ k ≤ J, ∀ x : ℝ, |(∑ j ∈ Finset.range k, d j) * x| ≤ M * |x| := by
    intro k hk x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hd k hk) (abs_nonneg _)
  rw [sum_Ico_mul_eq_prefix_sub d w hli, mul_add, mul_add, Finset.mul_sum]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (hprod i hi _) (hprod l (hli.trans hi) _))) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  exact hprod (j + 1) (by have := (Finset.mem_Ico.1 hj).2; omega) _

end SigmaModel
