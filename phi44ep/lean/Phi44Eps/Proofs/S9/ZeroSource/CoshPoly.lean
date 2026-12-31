module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The truncated hyperbolic cosine

Paper `paper/phi44eps.tex`, lines 2754–2762, Step 1 of the proof of Proposition 9.1: the polynomial `cosh_N(s) = ∑_{j ≤ N} s^{2j}/(2j)!`, its product inequality
`cosh_N(s+t) + cosh_N(s-t) ≤ 2 cosh_N(s) cosh_N(t)`, and `s cosh_N'(s) ≥ 2 (cosh_N(s) - 1)`.
-/

public section

open Finset Filter
open scoped Nat Topology

namespace Phi44Eps.Proofs.ZeroSource

/-- `cosh_N(s) = ∑_{j ≤ N} s^{2j}/(2j)!`. -/
@[expose] noncomputable def coshN (N : ℕ) (s : ℝ) : ℝ := ∑ j ∈ range (N + 1), s ^ (2 * j) / ((2 * j)! : ℝ)

/-- `s cosh_N'(s)`. -/
@[expose] noncomputable def eulerN (N : ℕ) (s : ℝ) : ℝ := ∑ j ∈ range (N + 1), (2 * j : ℝ) * (s ^ (2 * j) / ((2 * j)! : ℝ))

private theorem term_nonneg (s : ℝ) (j : ℕ) : 0 ≤ s ^ (2 * j) / ((2 * j)! : ℝ) :=
  div_nonneg ((even_two_mul j).pow_nonneg s) (Nat.cast_nonneg _)

theorem coshN_eq (N : ℕ) (s : ℝ) : coshN N s = 1 + ∑ j ∈ range N, s ^ (2 * (j + 1)) / ((2 * (j + 1))! : ℝ) := by
  rw [coshN, sum_range_succ', add_comm]
  simp

theorem one_le_coshN (N : ℕ) (s : ℝ) : 1 ≤ coshN N s := by
  rw [coshN_eq]
  exact le_add_of_nonneg_right (sum_nonneg fun j _ => term_nonneg s (j + 1))

theorem coshN_nonneg (N : ℕ) (s : ℝ) : 0 ≤ coshN N s := zero_le_one.trans (one_le_coshN N s)

theorem coshN_le_cosh (N : ℕ) (s : ℝ) : coshN N s ≤ Real.cosh s :=
  sum_le_hasSum _ (fun j _ => term_nonneg s j) (Real.hasSum_cosh s)

theorem tendsto_coshN (s : ℝ) : Tendsto (fun N => coshN N s) atTop (𝓝 (Real.cosh s)) :=
  (Real.hasSum_cosh s).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem cosh_le_exp_abs (s : ℝ) : Real.cosh s ≤ Real.exp |s| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h := Real.exp_le_exp.2 (neg_le_self (abs_nonneg s))
  linarith

theorem two_mul_sub_one_le_eulerN (N : ℕ) (s : ℝ) : 2 * (coshN N s - 1) ≤ eulerN N s := by
  have h : eulerN N s = ∑ j ∈ range N, (2 * ((j + 1 : ℕ) : ℝ)) * (s ^ (2 * (j + 1)) / ((2 * (j + 1))! : ℝ)) := by
    rw [eulerN, sum_range_succ']
    simp
  rw [h, coshN_eq, add_sub_cancel_left, mul_sum]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (term_nonneg s (j + 1))
  push_cast
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

/-- For a small rate `b` the excess over one is quadratic in `b`. -/
theorem coshN_sub_one_le (N : ℕ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hbc : b ≤ c) (t : ℝ) : coshN N (b * t) - 1 ≤ (b / c) ^ 2 * Real.exp (c * |t|) := by
  have h0 : 0 ≤ b / c := div_nonneg hb hc.le
  have h1 : b / c ≤ 1 := (div_le_one hc).2 hbc
  have h2 : coshN N (b * t) - 1 ≤ (b / c) ^ 2 * (coshN N (c * t) - 1) := by
    rw [coshN_eq, coshN_eq, add_sub_cancel_left, add_sub_cancel_left, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h3 : (b * t) ^ (2 * (j + 1)) = (b / c) ^ (2 * (j + 1)) * (c * t) ^ (2 * (j + 1)) := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [h3, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 (by omega)) (term_nonneg _ (j + 1))
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have h4 := (coshN_le_cosh N (c * t)).trans (cosh_le_exp_abs (c * t))
  rw [abs_mul, abs_of_pos hc] at h4
  linarith

private theorem sum_even_terms (f : ℕ → ℝ) (hf : ∀ i, f (2 * i + 1) = 0) (j : ℕ) : ∑ m ∈ range (2 * j + 1), f m = ∑ i ∈ range (j + 1), f (2 * i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih, hf, add_zero, sum_range_succ (fun i => f (2 * i)) (j + 1)]
    rfl

/-- The terms of order `2j` in the addition formula. -/
private theorem pow_add_pow (s t : ℝ) (j : ℕ) : ((s + t) ^ (2 * j) + (s - t) ^ (2 * j)) / ((2 * j)! : ℝ) =
    2 * ∑ i ∈ range (j + 1), t ^ (2 * i) / ((2 * i)! : ℝ) * (s ^ (2 * (j - i)) / ((2 * (j - i))! : ℝ)) := by
  have h1 : (s + t) ^ (2 * j) + (s - t) ^ (2 * j) = ∑ m ∈ range (2 * j + 1), (t ^ m + (-t) ^ m) * s ^ (2 * j - m) * ((2 * j).choose m : ℝ) := by
    rw [add_comm s t, sub_eq_neg_add, add_pow, add_pow, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by ring
  rw [h1, sum_even_terms _ (fun i => by rw [(odd_two_mul_add_one i).neg_pow]; ring) j, sum_div, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have h2 : ((2 * j).choose (2 * i) : ℝ) = ((2 * j)! : ℝ) / (((2 * i)! : ℝ) * ((2 * j - 2 * i)! : ℝ)) := Nat.cast_choose ℝ (by omega)
  have h3 : ((2 * j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [h2, (even_two_mul i).neg_pow, Nat.mul_sub]
  field_simp
  ring

/-- The product inequality (line 2758). -/
theorem coshN_add_add_sub_le (N : ℕ) (s t : ℝ) : coshN N (s + t) + coshN N (s - t) ≤ 2 * (coshN N s * coshN N t) := by
  have h1 : coshN N (s + t) + coshN N (s - t) =
      2 * ∑ j ∈ range (N + 1), ∑ i ∈ range (j + 1), t ^ (2 * i) / ((2 * i)! : ℝ) * (s ^ (2 * (j - i)) / ((2 * (j - i))! : ℝ)) := by
    rw [coshN, coshN, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by rw [← add_div, pow_add_pow]
  rw [h1, mul_comm (coshN N s), coshN, coshN, sum_mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [sum_range_diag_flip (N + 1) fun i m => t ^ (2 * i) / ((2 * i)! : ℝ) * (s ^ (2 * m) / ((2 * m)! : ℝ))]
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) fun m _ _ => mul_nonneg (term_nonneg t i) (term_nonneg s m)

end Phi44Eps.Proofs.ZeroSource
