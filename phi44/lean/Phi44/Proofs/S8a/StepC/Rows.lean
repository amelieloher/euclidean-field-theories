module

public import Phi44.Defs.S8a.Tensor
public import Phi44.Defs.S7.Admissible
import Phi44.Proofs.S7.Convex.Envelope
import Mathlib.Tactic.Linarith

/-! # Weighted row sums for the quadratic remainder in Theorem 8.10 -/

open Finset Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- At double the rate, the two-site envelope controls the weighted row sum
used in the quadratic remainder (paper lines 1657 and 2094–2097). -/
public theorem stepC_weighted_row {r : ℝ} (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (F : Matrix (TorusSite N) (TorusSite N) ℝ)
      (ε : ℝ), 0 ≤ ε → (∀ x y, |F x y| ≤ ε * env (2 * r) 1 ![x, y]) →
      ∀ x, ∑ y, Real.exp (r * torusDist x y) * |F x y| ≤ B * ε := by
  let s := r / 2
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨convexExpMass s ^ 2, pow_pos (convexExpMass_pos hs) _, ?_⟩
  intro N _ F ε hε hF x
  have hterm (y : TorusSite N) :
      Real.exp (r * torusDist x y) * |F x y| ≤
        ε * ∑ z : TorusSite N, Real.exp (-s * torusDist x z) * Real.exp (-s * torusDist z y) := by
    refine (mul_le_mul_of_nonneg_left (hF x y) (Real.exp_nonneg _)).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hε
    simp only [env, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.one_apply, one_mul, mul_sum]
    apply sum_le_sum
    intro z _
    rw [← Real.exp_add, ← Real.exp_add, torusDist_comm x z]
    apply Real.exp_le_exp.mpr
    have ht := mul_le_mul_of_nonneg_left (convex_dist_triangle x z y) hr.le
    rw [torusDist_comm x z] at ht
    have hx : 0 ≤ torusDist z x := Real.sqrt_nonneg _
    have hy : 0 ≤ torusDist z y := Real.sqrt_nonneg _
    dsimp [s]
    nlinarith only [ht, mul_nonneg hr.le hx, mul_nonneg hr.le hy]
  calc
    _ ≤ ∑ y, ε * ∑ z : TorusSite N, Real.exp (-s * torusDist x z) * Real.exp (-s * torusDist z y) :=
      sum_le_sum fun y _ => hterm y
    _ = ε * ∑ z : TorusSite N, Real.exp (-s * torusDist x z) *
        ∑ y : TorusSite N, Real.exp (-s * torusDist z y) := by
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ ≤ ε * ∑ z : TorusSite N, Real.exp (-s * torusDist x z) * convexExpMass s := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (convex_sum_exp s hs z) (Real.exp_nonneg _)) hε
    _ ≤ _ := by
      rw [← sum_mul, pow_two, mul_comm _ ε]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (convex_sum_exp s hs x) (convexExpMass_pos hs).le) hε

end Phi44.Proofs
