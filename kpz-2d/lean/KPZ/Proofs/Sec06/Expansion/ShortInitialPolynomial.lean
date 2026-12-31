module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Ring.GeomSum

/-! Polynomial replacement for the short-initial normalization in
Step 6 of the proof of Theorem 6.4. A finite geometric polynomial gives the required
vanishing remainder after multiplication by the normalizing mass. -/

namespace KPZ.Expansion

open Polynomial

/-- Truncate the geometric series for each of the `q` factors of the reciprocal. -/
@[expose] public noncomputable def shortInitialPolynomial (q k : ℕ) : Polynomial ℝ :=
  (∑ j ∈ Finset.range (2 * k + 2), (-X) ^ j) ^ q

public theorem shortInitialPolynomial_at_zero (q k : ℕ) :
    (shortInitialPolynomial q k).eval 0 = 1 := by
  simp only [shortInitialPolynomial, eval_pow, eval_finsetSum, eval_neg, eval_X, neg_zero]
  have h : (∑ j ∈ Finset.range (2 * k + 2), (0 : ℝ) ^ j) = 1 := by
    rw [Finset.sum_eq_single 0, pow_zero]
    · intro j _ hj
      exact zero_pow hj
    · simp only [Finset.mem_range, show 0 < 2 * k + 2 by omega, not_true_eq_false, false_implies]
  rw [h, one_pow]

public theorem shortInitialPolynomial_degree (q k : ℕ) :
    (shortInitialPolynomial q k).natDegree ≤ q * (2 * k + 1) := by
  have hh : (∑ j ∈ Finset.range (2 * k + 2), (-X : Polynomial ℝ) ^ j).natDegree ≤
      2 * k + 1 := by
    apply natDegree_sum_le_of_forall_le _ _
    intro j hj
    obtain hj' := Finset.mem_range.mp hj
    rw [natDegree_pow, natDegree_neg, natDegree_X, mul_one]
    omega
  unfold shortInitialPolynomial
  rw [natDegree_pow]
  exact Nat.mul_le_mul_left q hh

private theorem one_sub_pow_le {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (q : ℕ) :
    1 - x ^ q ≤ q * (1 - x) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    calc
      _ = (1 - x ^ q) + x ^ q * (1 - x) := by ring
      _ ≤ _ := add_le_add ih (mul_le_of_le_one_left (sub_nonneg.mpr hx₁) (pow_le_one₀ hx hx₁))

/-- The factor from the unnormalised product cancels the apparent singularity
at zero, with the same power of `|z-1|` as in Step 6 of the proof of Theorem 6.4. -/
public theorem shortInitialPolynomial_remainder (q k : ℕ) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 2) :
    |1 - z ^ q * (shortInitialPolynomial q k).eval (z-1)| ≤ q * |z-1| ^ (2*k+2) := by
  have he : z * (∑ j ∈ Finset.range (2 * k + 2), (1-z) ^ j) = 1 - (1-z) ^ (2 * k + 2) := by
    have h := geom_sum_mul (1 - z) (2 * k + 2)
    rw [show 1-z-1 = -z by ring] at h
    linarith only [h, mul_comm z (∑ j ∈ Finset.range (2*k+2), (1-z)^j)]
  have heval : z ^ q * (shortInitialPolynomial q k).eval (z-1) =
      (1 - (1-z) ^ (2*k+2)) ^ q := by
    simp only [shortInitialPolynomial, eval_pow, eval_finsetSum, eval_neg, eval_X, ← mul_pow]
    simp_rw [neg_sub, he]
  have habs : |1-z| ≤ 1 := abs_le.mpr ⟨by linarith only [hz.2], by linarith only [hz.1]⟩
  have habspow : (1-z) ^ (2*k+2) = |z-1| ^ (2*k+2) := by
    rw [← abs_neg, neg_sub]
    exact ((show Even (2*k+2) from ⟨k+1, by omega⟩).pow_abs (1-z)).symm
  have hx : 0 ≤ 1 - (1-z) ^ (2*k+2) := by
    rw [sub_nonneg, habspow, ← abs_sub_comm]
    exact pow_le_one₀ (abs_nonneg _) habs
  have hx₁ : 1 - (1-z) ^ (2*k+2) ≤ 1 :=
    sub_le_self _ (habspow ▸ pow_nonneg (abs_nonneg _) _)
  rw [heval, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hx hx₁))]
  have hh := one_sub_pow_le hx hx₁ q
  rw [sub_sub_cancel] at hh
  rw [← habspow]
  exact hh

end KPZ.Expansion
