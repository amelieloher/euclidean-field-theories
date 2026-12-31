module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Logarithm on the positive half-line
Scalar Taylor remainder used in P2:L5270–5273. The Lagrange remainder gives
the same bound as the integrated geometric identity.
-/

public section

namespace SigmaModel
namespace EntropyRootAnalysis

open Set Finset

private theorem real_log_deriv_succ (n : ℕ) (x : ℝ) :
    iteratedDeriv (n + 1) Real.log x =
      (-1 : ℝ) ^ n * n.factorial * x ^ (-1 - (n : ℤ)) := by
  rw [iteratedDeriv_succ', Real.deriv_log', iteratedDeriv_eq_iterate, iter_deriv_inv]

private theorem real_log_coeff (n : ℕ) :
    iteratedDeriv n Real.log 1 / (n.factorial : ℝ) = (-1 : ℝ) ^ (n + 1) / n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [real_log_deriv_succ, one_zpow, mul_one, Nat.factorial_succ]
    push_cast
    field_simp
    rw [show n + 1 + 1 = n + 2 by omega, pow_add]
    norm_num

/-- On the full nonnegative half-line the error is bounded by the next
Taylor term in absolute value, even beyond the convergence radius. -/
theorem log_one_add_taylor_bound (x : ℝ) (hx : 0 ≤ x) (l : ℕ) :
    |Real.log (1 + x) -
      ∑ k ∈ range (l + 1), (-1 : ℝ) ^ (k + 1) * x ^ k / k| ≤
        x ^ (l + 1) / (l + 1 : ℝ) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [Finset.sum_range_succ']
    simp
  have hne : (1 : ℝ) ≠ 1 + x := by linarith
  have hle : (1 : ℝ) ≤ 1 + x := by linarith
  have hcd : ContDiffOn ℝ (l + 1) Real.log (uIcc 1 (1 + x)) := by
    apply Real.contDiffOn_log.mono
    rw [uIcc_of_le hle]
    intro y hy
    have := hy.1
    simp
    linarith
  obtain ⟨y, hy, hyrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hcd
  rw [uIoo_of_le hle] at hy
  have hs : taylorWithinEval Real.log l (uIcc 1 (1 + x)) 1 (1 + x) =
      ∑ k ∈ range (l + 1), (-1 : ℝ) ^ (k + 1) * x ^ k / k := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      ((Real.contDiffAt_log).2 one_ne_zero) (left_mem_uIcc)]
    simp only [add_sub_cancel_left, smul_eq_mul]
    calc
      _ = (iteratedDeriv k Real.log 1 / (k.factorial : ℝ)) * x ^ k := by ring
      _ = _ := by rw [real_log_coeff]; ring
  rw [hs, add_sub_cancel_left, real_log_deriv_succ] at hyrem
  have hypos : 0 ≤ y := by linarith [hy.1]
  rw [hyrem, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (zpow_nonneg hypos _),
    abs_of_nonneg (pow_nonneg hx.le _), abs_of_nonneg (Nat.cast_nonneg _)]
  have h := zpow_le_one_of_nonpos₀ hy.1.le (show -1 - (l : ℤ) ≤ 0 by omega)
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (0 : ℝ) < l.factorial := by positivity
  calc
    _ ≤ ((l.factorial : ℝ) * 1 * x ^ (l + 1)) /
        ((l + 1 : ℝ) * l.factorial) := by gcongr
    _ = _ := by field_simp
end EntropyRootAnalysis
end SigmaModel
