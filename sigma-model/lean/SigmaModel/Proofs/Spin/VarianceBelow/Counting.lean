module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Counting a quadratic form with grouped indices
A finite row estimate and the quadratic-form bound for L3761–L3772.
-/

public section

namespace SigmaModel.SpinVarianceProof

open Finset

/-- The square sum of a pullback costs at most the maximum fibre cardinality. -/
theorem pullback_square_sum {I G : Type*} [Fintype G] [DecidableEq G]
    (s : Finset I) (g : I → G) (k : G → ℝ) (M : ℝ)
    (hf : ∀ y, ((s.filter fun x => g x = y).card : ℝ) ≤ M ^ 2) :
    (∑ x ∈ s, k (g x) ^ 2) ≤ M ^ 2 * ∑ y, k y ^ 2 := by
  rw [← sum_fiberwise s g]
  calc
    _ = ∑ y, ((s.filter fun x => g x = y).card : ℝ) * k y ^ 2 := by
      apply sum_congr rfl
      intro y _
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hf y) (sq_nonneg _)

/-- A nonnegative symmetric majorant with squared row bounds controls a quadratic
form on any finite subset pulled back through a map of bounded fibre size. -/
theorem pullback_quadratic_le {I G : Type*} [Fintype G] [DecidableEq G]
    (s : Finset I) (g : I → G) (c : I → ℝ) (U : I → I → ℝ) (k : G → G → ℝ)
    {M N D : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hc : (s.card : ℝ) ≤ N ^ 2)
    (hf : ∀ y, ((s.filter fun x => g x = y).card : ℝ) ≤ M ^ 2)
    (hk : ∀ x y, 0 ≤ k x y) (hsym : ∀ x y, k x y = k y x)
    (hrow : ∀ x, ∑ y, k x y ^ 2 ≤ D ^ 2)
    (hU : ∀ x ∈ s, ∀ y ∈ s, |U x y| ≤ k (g x) (g y)) :
    |∑ x ∈ s, ∑ y ∈ s, c x * c y * U x y| ≤
      N * M * D * ∑ x ∈ s, c x ^ 2 := by
  have hmass (x : I) : ∑ y ∈ s, k (g x) (g y) ≤ N * M * D := by
    have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun y => k (g x) (g y))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsum := (pullback_square_sum s g (k (g x)) M hf).trans
      (mul_le_mul_of_nonneg_left (hrow (g x)) (sq_nonneg M))
    have hn : 0 ≤ ∑ y ∈ s, k (g x) (g y) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    apply (sq_le_sq₀ (sum_nonneg fun y _ => hk _ _) (by positivity)).mp
    calc
      _ ≤ (s.card : ℝ) * ∑ y ∈ s, k (g x) (g y) ^ 2 := hcs
      _ ≤ N ^ 2 * (M ^ 2 * D ^ 2) := mul_le_mul hc hsum hn (sq_nonneg N)
      _ = _ := by ring
  calc
    _ ≤ ∑ x ∈ s, ∑ y ∈ s, |c x| * |c y| * k (g x) (g y) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hU x hx y hy) (by positivity)
    _ ≤ ∑ x ∈ s, ∑ y ∈ s, (c x ^ 2 + c y ^ 2) / 2 * k (g x) (g y) := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_right _ (hk _ _)
      nlinarith [sq_nonneg (|c x| - |c y|), sq_abs (c x), sq_abs (c y)]
    _ = ∑ x ∈ s, c x ^ 2 * ∑ y ∈ s, k (g x) (g y) := by
      have he : (∑ x ∈ s, ∑ y ∈ s, c y ^ 2 * k (g x) (g y)) =
          ∑ x ∈ s, ∑ y ∈ s, c x ^ 2 * k (g x) (g y) := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hsym]
      simp only [add_div, add_mul, div_mul_eq_mul_div, sum_add_distrib]
      simp_rw [div_eq_mul_inv, ← sum_mul]
      rw [he]
      simp only [← mul_sum]
      ring
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun x _ => by
        rw [mul_comm (N * M * D)]
        exact mul_le_mul_of_nonneg_left (hmass x) (sq_nonneg _)

end SigmaModel.SpinVarianceProof
