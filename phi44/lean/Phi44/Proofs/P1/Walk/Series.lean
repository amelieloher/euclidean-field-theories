module

public import Phi44.Statements.Foundations.P1b.Walk
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Exponential generating functions for walk counts. -/

@[expose] public noncomputable section

open Set Metric

namespace Phi44.Proofs.Walk

/-- The (k)-th term with coefficient (a) in an exponential generating function. -/
def term (a t : ℝ) (k : ℕ) : ℝ := t ^ k / (k.factorial : ℝ) * a

/-- Exponential generating function of the coefficient sequence. -/
def generating (a : ℕ → ℝ) (t : ℝ) : ℝ := ∑' k, term (a k) t k

private theorem term_norm_le {a t R M : ℝ} {k : ℕ} (ht : |t| ≤ R) (hR : 0 ≤ R)
    (ha : |a| ≤ M * 8 ^ k) :
    ‖term a t k‖ ≤ M * ((8 * R) ^ k / (k.factorial : ℝ)) := by
  simp only [term, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
  have hfac : 0 ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ (R ^ k / (k.factorial : ℝ)) * (M * 8 ^ k) :=
      mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht _) hfac)
        ha (abs_nonneg _) (div_nonneg (pow_nonneg hR _) hfac)
    _ = _ := by rw [mul_pow]; ring

theorem summable_term {a : ℕ → ℝ} {M : ℝ} (ha : ∀ k, |a k| ≤ M * 8 ^ k) (t : ℝ) :
    Summable (fun k => term (a k) t k) :=
  .of_norm_bounded ((Real.summable_pow_div_factorial (8 * |t|)).mul_left M)
    fun _ => term_norm_le le_rfl (abs_nonneg t) (ha _)

private theorem deriv_term_succ (a t : ℝ) (k : ℕ) :
    HasDerivAt (fun s => term a s (k + 1)) (term a t k) t := by
  unfold term
  convert (((hasDerivAt_pow (k + 1) t).div_const ((k + 1).factorial : ℝ)).mul_const a)
    using 1
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem generating_deriv {a : ℕ → ℝ} {M : ℝ} (ha : ∀ k, |a k| ≤ M * 8 ^ k) (t : ℝ) :
    HasDerivAt (generating a) (generating (fun k => a (k + 1)) t) t := by
  have hshift (k : ℕ) : |a (k + 1)| ≤ (8 * M) * 8 ^ k := by
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using ha (k + 1)
  have heq (r : ℝ) : generating a r = a 0 + ∑' k, term (a (k + 1)) r (k + 1) := by
    rw [generating, (summable_term ha r).tsum_eq_zero_add]
    simp [term]
  have hb (k : ℕ) (r : ℝ) (hr : r ∈ ball t 1) :
      ‖term (a (k + 1)) r k‖ ≤ (8 * M) * ((8 * (|t| + 1)) ^ k / (k.factorial : ℝ)) := by
    apply term_norm_le _ (by positivity) (hshift k)
    rw [mem_ball, Real.dist_eq] at hr
    calc
      |r| = |r - t + t| := by rw [sub_add_cancel]
      _ ≤ |r - t| + |t| := abs_add_le _ _
      _ ≤ |t| + 1 := by linarith
  have hsum : Summable (fun k : ℕ => term (a (k + 1)) t (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_term ha t)
  have hD : HasDerivAt (fun r => ∑' k : ℕ, term (a (k + 1)) r (k + 1))
      (∑' k : ℕ, term (a (k + 1)) t k) t :=
    hasDerivAt_tsum_of_isPreconnected
      (u := fun k : ℕ => (8 * M) * ((8 * (|t| + 1)) ^ k / (k.factorial : ℝ)))
      (t := ball t 1) (y₀ := t)
      ((Real.summable_pow_div_factorial (8 * (|t| + 1))).mul_left _)
      isOpen_ball (convex_ball t 1).isPreconnected
      (fun k r _ => deriv_term_succ (a (k + 1)) r k) hb
      (mem_ball_self zero_lt_one) hsum (mem_ball_self zero_lt_one)
  rw [show generating a = _ from funext heq]
  exact hD.const_add (a 0)

theorem generating_zero {a : ℕ → ℝ} {M : ℝ} (ha : ∀ k, |a k| ≤ M * 8 ^ k) :
    generating a 0 = a 0 := by
  rw [generating, (summable_term ha 0).tsum_eq_zero_add]
  simp [term, zero_pow (Nat.succ_ne_zero _)]

end Phi44.Proofs.Walk
