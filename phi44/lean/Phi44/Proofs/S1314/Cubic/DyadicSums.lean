module

public import Phi44.Proofs.S1314.Cubic.MomentumCounting
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Nat.Log

/-!
# Summing the dyadic momentum shells

The reciprocal rate denominators telescope, giving both the uniform
small-rate bound and the upper tail at line 4857.
-/

open Finset

namespace Phi44.Proofs

private theorem cubic_dyadic_reciprocal {u x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    x / (u + x) ^ 2 ≤ (4 / 3) * ((u + x)⁻¹ - (u + 4 * x)⁻¹) := by
  have hd : 0 < u + x := by positivity
  have hd₄ : 0 < u + 4 * x := by positivity
  field_simp [hd, hd₄]
  nlinarith only [mul_nonneg hu.le hx.le]

private theorem cubic_dyadic_telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, (f k - f (k + 1))) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

/-- A finite collection of shells starting at squared radius `x` is
bounded by the reciprocal of the rate plus `x`. -/
public theorem cubic_dyadic_rate_sum {u x : ℝ} (hu : 0 < u) (hx : 0 < x) (n : ℕ) :
    (∑ k ∈ range n, (x * 4 ^ k) / (u + x * 4 ^ k) ^ 2) ≤ (4 / 3) / (u + x) := by
  let f (k : ℕ) := (u + x * (4 : ℝ) ^ k)⁻¹
  have hf (k : ℕ) : 0 ≤ f k := by dsimp [f]; positivity
  have hk (k : ℕ) : (x * 4 ^ k) / (u + x * 4 ^ k) ^ 2 ≤ (4 / 3) * (f k - f (k + 1)) := by
    convert cubic_dyadic_reciprocal hu (show 0 < x * 4 ^ k by positivity) using 3
    dsimp [f]
    rw [pow_succ]
    ring
  refine (sum_le_sum (fun k _ => hk k)).trans ?_
  rw [← mul_sum, cubic_dyadic_telescope]
  dsimp [f] at hf ⊢
  simp only [pow_zero, mul_one]
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (hf n)) (by norm_num)

/-- A finite collection of shells ending at squared radius `x * 4 ^ n`
is bounded by that squared radius times the inverse squared rate. -/
public theorem cubic_dyadic_small_sum {u x : ℝ} (hu : 0 < u) (hx : 0 < x) (n : ℕ) :
    (∑ k ∈ range (n + 1), (x * 4 ^ k) / (u + x * 4 ^ k) ^ 2) ≤
      (4 / 3) * (x * 4 ^ n) / u ^ 2 := by
  refine (sum_le_sum (g := fun k => (x * 4 ^ k) / u ^ 2) fun k _ =>
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hu.le (by linarith only [show 0 ≤ x * 4 ^ k by positivity]) 2)).trans ?_
  rw [← sum_div, ← mul_sum, geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1), pow_succ]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [hx.le]

end Phi44.Proofs
