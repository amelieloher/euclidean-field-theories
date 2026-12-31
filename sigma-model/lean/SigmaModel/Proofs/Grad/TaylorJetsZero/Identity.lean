module

public import SigmaModel.Defs.Compact.Tests
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The exact quartic form of the incoming energy, for `GradTaylorJetsZero`

P2:L3110–3128.  With the block observation, the precision `A = K + QᵀQ` of the step and the
relation `A P = Qᵀ`, the observation and kinetic energies of unit fine spins, less the frame
quadratic form, are a sum of quartic block terms, pair terms and a function of the coarse
field alone.
-/

public section

open scoped Matrix

namespace SigmaModel.GradTaylorJetsZero

open SigmaModel.Compact

variable {ι μ : Type*} [Fintype ι] [Fintype μ]

/-- A symmetric weight may exchange the two sites of its summand. -/
theorem sum_sym (A : Matrix ι ι ℝ) (hA : Aᵀ = A) (f : ι → ι → ℝ) :
    ∑ x, ∑ y, A x y * f y x = ∑ x, ∑ y, A x y * f x y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← Matrix.transpose_apply A x y, hA]

/-- The distance from a unit vector to the direction of `m`, against the distance to `m`. -/
theorem half_sq_hat {n : ℕ} (e m : Amb n) (he : ‖e‖ = 1) (hm : m ≠ 0) :
    ‖e - hat m‖ ^ 2 / 2 = ‖e - m‖ ^ 2 / 2 +
      (-(1 - ‖m‖) ^ 2 / 2 + (1 - ‖m‖) * (1 - inner ℝ e (hat m))) := by
  have h0 : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have h1 : ‖hat m‖ = 1 := by
    rw [hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  have h2 : inner ℝ e m = ‖m‖ * inner ℝ e (hat m) := by
    rw [hat, real_inner_smul_right, mul_inv_cancel_left₀ h0]
  rw [norm_sub_sq_real, norm_sub_sq_real, he, h1, h2]
  ring

variable (A K : Matrix ι ι ℝ) (Q : Matrix μ ι ℝ) (P : Matrix ι μ ℝ) {n : ℕ}

omit [Fintype μ] in
/-- The block mean paired with the coarse spin, through the prediction. -/
theorem sum_inner_mean [Fintype μ] (hsym : Aᵀ = A) (hAP : A * P = Qᵀ)
    (e : μ → Amb n) (q : ι → Amb n) :
    ∑ Y, inner ℝ (e Y) (∑ y, Q Y y • q y) =
      ∑ x, ∑ y, A x y * inner ℝ (∑ Y, P x Y • e Y) (q y) := by
  have h (Y : μ) (y : ι) : Q Y y = ∑ x, A x y * P x Y := by
    rw [← Matrix.transpose_apply Q y Y, ← hAP, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Matrix.transpose_apply A x y, hsym]
  simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right, h,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun Y _ => ?_
  ring

/-- The squared block means are the `QᵀQ` form. -/
theorem sum_sq_mean (q : ι → Amb n) :
    ∑ Y, ‖∑ y, Q Y y • q y‖ ^ 2 = ∑ x, ∑ y, (Qᵀ * Q) x y * inner ℝ (q x) (q y) := by
  have h (Y : μ) : ‖∑ y, Q Y y • q y‖ ^ 2 =
      ∑ x, ∑ y, Q Y x * Q Y y * inner ℝ (q x) (q y) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  simp only [h, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

/-- The exact quartic form. -/
theorem quartic_identity (hA : A = K + Qᵀ * Q) (hsym : Aᵀ = A) (hAP : A * P = Qᵀ)
    (e : μ → Amb n) (he : ∀ Y, ‖e Y‖ = 1) (q f T a : ι → Amb n) (ν : ι → ℝ)
    (ha : ∀ x, a x = ∑ Y, P x Y • e Y) (hq : ∀ x, q x = a x + (f x + ν x • T x))
    (horth : ∀ x, inner ℝ (f x) (T x) = 0) (hm : ∀ Y, ∑ y, Q Y y • q y ≠ 0) :
    (∑ x, ∑ y, K x y * inner ℝ (q x) (q y)) / 2 +
        ∑ Y, ‖e Y - hat (∑ y, Q Y y • q y)‖ ^ 2 / 2 -
        (∑ x, ∑ y, A x y * inner ℝ (f x) (f y)) / 2 =
      ∑ Y, (-(1 - ‖∑ y, Q Y y • q y‖) ^ 2 / 2 +
          (1 - ‖∑ y, Q Y y • q y‖) * (1 - inner ℝ (e Y) (hat (∑ y, Q Y y • q y)))) +
        ∑ x, ∑ y, A x y * (ν y * inner ℝ (f x) (T y - T x) +
          ν x * ν y * inner ℝ (T x) (T y) / 2) +
        (∑ Y, ‖e Y‖ ^ 2 / 2 - (∑ x, ∑ y, A x y * inner ℝ (a x) (a y)) / 2) := by
  have h1 : ∑ Y, ‖e Y - hat (∑ y, Q Y y • q y)‖ ^ 2 / 2 =
      ∑ Y, ‖e Y - ∑ y, Q Y y • q y‖ ^ 2 / 2 +
      ∑ Y, (-(1 - ‖∑ y, Q Y y • q y‖) ^ 2 / 2 +
        (1 - ‖∑ y, Q Y y • q y‖) * (1 - inner ℝ (e Y) (hat (∑ y, Q Y y • q y)))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun Y _ => half_sq_hat _ _ (he Y) (hm Y)
  have h2 : ∑ Y, ‖e Y - ∑ y, Q Y y • q y‖ ^ 2 / 2 =
      ∑ Y, ‖e Y‖ ^ 2 / 2 - ∑ Y, inner ℝ (e Y) (∑ y, Q Y y • q y) +
        (∑ Y, ‖∑ y, Q Y y • q y‖ ^ 2) / 2 := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [norm_sub_sq_real]
    ring
  have h3 : ∑ Y, inner ℝ (e Y) (∑ y, Q Y y • q y) =
      ∑ x, ∑ y, A x y * inner ℝ (a x) (q y) := by
    rw [sum_inner_mean A Q P hsym hAP]
    simp only [← ha]
  have h4 : (∑ x, ∑ y, K x y * inner ℝ (q x) (q y)) +
      ∑ Y, ‖∑ y, Q Y y • q y‖ ^ 2 = ∑ x, ∑ y, A x y * inner ℝ (q x) (q y) := by
    rw [sum_sq_mean, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hA, Matrix.add_apply]
    ring
  have h5 : ∑ x, ∑ y, A x y * inner ℝ (q x) (q y) =
      2 * (∑ x, ∑ y, A x y * inner ℝ (a x) (q y)) -
        (∑ x, ∑ y, A x y * inner ℝ (a x) (a y)) +
        (∑ x, ∑ y, A x y * inner ℝ (f x) (f y)) +
        2 * ∑ x, ∑ y, A x y * (ν y * inner ℝ (f x) (T y - T x) +
          ν x * ν y * inner ℝ (T x) (T y) / 2) := by
    have hs1 := sum_sym A hsym fun x y => inner ℝ (a x) (q y)
    have hs2 := sum_sym A hsym fun x y => inner ℝ (f x) (ν y • T y)
    have hpt (x y : ι) : inner ℝ (q x) (q y) =
        inner ℝ (a x) (q y) + inner ℝ (a y) (q x) - inner ℝ (a x) (a y) +
          (inner ℝ (f x) (f y) + inner ℝ (f x) (ν y • T y) + inner ℝ (f y) (ν x • T x) +
            ν x * ν y * inner ℝ (T x) (T y)) := by
      have hx : q x - a x = f x + ν x • T x := by rw [hq, add_sub_cancel_left]
      have hy : q y - a y = f y + ν y • T y := by rw [hq y, add_sub_cancel_left]
      have h : inner ℝ (q x - a x) (q y - a y) =
          inner ℝ (f x + ν x • T x) (f y + ν y • T y) := by rw [hx, hy]
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right] at h ⊢
      rw [real_inner_comm (a y) (q x), real_inner_comm (f y) (T x)] at h
      linear_combination h
    have hpair (x y : ι) : ν y * inner ℝ (f x) (T y - T x) = inner ℝ (f x) (ν y • T y) := by
      rw [inner_sub_right, horth, sub_zero, real_inner_smul_right]
    simp only [hpt, hpair, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hs1, hs2]
    have hh : ∑ x, ∑ y, A x y * (ν x * ν y * inner ℝ (T x) (T y)) =
        2 * ∑ x, ∑ y, A x y * (ν x * ν y * inner ℝ (T x) (T y) / 2) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hh]
    ring
  rw [h1, h2, h3]
  linear_combination h4 / 2 + h5 / 2

end SigmaModel.GradTaylorJetsZero
