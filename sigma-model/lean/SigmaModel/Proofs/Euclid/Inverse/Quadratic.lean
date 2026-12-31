module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Symmetric quadratic error estimates for P2:L2566.
The cosh estimate is adapted from SigmaModel/Proofs/Bg/Kernels/Resolvent/CombesThomas.lean
(L2336), whose source is balaban-lean, Balaban/Green/CombesThomas.lean, Apache-2.0. -/

public section

open Finset

namespace SigmaModel.EuclidInverse

theorem cosh_error (s : ℝ) :
    0 ≤ Real.cosh s - 1 ∧ Real.cosh s - 1 ≤ |s| ^ 2 * Real.exp |s| := by
  refine ⟨sub_nonneg.mpr (Real.one_le_cosh s), ?_⟩
  rw [← Real.cosh_abs s, Real.cosh_eq, Real.exp_neg]
  set u := |s|
  have hu : 0 ≤ u := abs_nonneg _
  have hp := Real.exp_pos u
  have he : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr hu
  have hm : Real.exp u * (Real.exp u)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have hfirst : Real.exp u - 1 ≤ u * Real.exp u := by
    have h := Real.add_one_le_exp (-u)
    rw [Real.exp_neg] at h
    nlinarith [mul_le_mul_of_nonneg_right h hp.le]
  refine le_of_not_gt fun hgt => ?_
  have hgt' := mul_lt_mul_of_pos_right hgt hp
  have hs := mul_le_mul hfirst hfirst (sub_nonneg.mpr he) (by positivity)
  nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg (Real.exp u))]

theorem symmetrize {ι : Type*} [Fintype ι] (w : ι → ℝ) (Q : ι → ι → ℝ)
    (hs : ∀ x y, Q x y = Q y x) :
    (∑ x, ∑ y, Real.exp (w x - w y) * Q x y) =
      (∑ x, ∑ y, Q x y) + ∑ x, ∑ y, (Real.cosh (w x - w y) - 1) * Q x y := by
  have hswap : (∑ x, ∑ y, Real.exp (w y - w x) * Q x y) =
      ∑ x, ∑ y, Real.exp (w x - w y) * Q x y := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hs y x]
  simp_rw [Real.cosh_eq, neg_sub, sub_mul, add_div, add_mul, div_mul_eq_mul_div,
    sum_sub_distrib, sum_add_distrib, ← sum_div, hswap]
  ring_nf

theorem row_quadratic {ι : Type*} [Fintype ι]
    (E : ι → ι → ℝ) (hE : ∀ x y, 0 ≤ E x y)
    (hs : ∀ x y, E x y = E y x) (D : ℝ) (hr : ∀ x, ∑ y, E x y ≤ D)
    (v : ι → ℝ) :
    (∑ x, ∑ y, E x y * v x * v y) ≤ D * ∑ x, v x ^ 2 := by
  calc
    _ ≤ ∑ x, ∑ y, E x y * (v x ^ 2 + v y ^ 2) / 2 := by
      apply sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      have h := mul_nonneg (hE x y) (sq_nonneg (v x - v y))
      nlinarith
    _ = ∑ x, (∑ y, E x y) * v x ^ 2 := by
      have hswap : (∑ x, ∑ y, E x y * v y ^ 2) = ∑ x, ∑ y, E x y * v x ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hs y x]
      simp_rw [mul_add, add_div, sum_add_distrib, ← sum_div, hswap, ← sum_mul]
      ring
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hr x) (sq_nonneg _)

end SigmaModel.EuclidInverse
