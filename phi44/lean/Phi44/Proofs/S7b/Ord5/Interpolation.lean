module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar interpolation estimates for Proposition 7.13

Mean-value bounds for the odd and even combinations in (e.five),
paper lines 1430–1435. The endpoint estimates replace the integral
remainders when only their sizes are used.
-/

namespace Phi44.Proofs

open Set

private theorem ordFive_abs_sub_le {f g : ℝ → ℝ} {a b x y C : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc a b, |g t| ≤ C) :
    |f y - f x| ≤ C * |y - x| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt)
      (fun t ht => by simpa only [Real.norm_eq_abs] using hg t ht) hx hy

/-- A first-order endpoint estimate, used for the expansion in line 1458. -/
public theorem ordFive_interpolation {f g : ℝ → ℝ} {C : ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ C) :
    |f 1 - f 0| ≤ C := by
  simpa using ordFive_abs_sub_le
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) hd hg

/-- The odd combination in (e.five) differs from its first derivative at zero
by at most a bound on the third derivative. -/
public theorem ordFive_odd_interpolation {f g h j : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt g (h t) t)
    (hh : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt h (j t) t)
    (hj : ∀ t ∈ Icc (-1 : ℝ) 1, |j t| ≤ C) :
    |(f 1 - f (-1)) / 2 - g 0| ≤ C := by
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have habs : ∀ t ∈ Icc (-1 : ℝ) 1, |t - 0| ≤ 1 :=
    fun t ht => by rw [sub_zero]; exact abs_le.mpr ht
  have hC : 0 ≤ C := (abs_nonneg _).trans (hj 0 hzero)
  have hbound : ∀ t ∈ Icc (-1 : ℝ) 1, |h t - h 0| ≤ C := by
    intro t ht
    simpa only [sub_zero, mul_one] using
      (ordFive_abs_sub_le hzero ht hh hj).trans (mul_le_mul_of_nonneg_left (habs t ht) hC)
  let G := fun t => g t - h 0 * t
  have hG : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt G (h t - h 0) t := by
    intro t ht
    simpa only [G, mul_one, id_eq] using (hg t ht).fun_sub ((hasDerivAt_id t).const_mul (h 0))
  have hGbound : ∀ t ∈ Icc (-1 : ℝ) 1, |G t - G 0| ≤ C := by
    intro t ht
    simpa only [sub_zero, mul_one] using
      (ordFive_abs_sub_le hzero ht hG hbound).trans (mul_le_mul_of_nonneg_left (habs t ht) hC)
  let F := fun t => f t - G 0 * t - h 0 * t ^ 2 / 2
  have hF : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt F (G t - G 0) t := by
    intro t ht
    have he : g t - G 0 * 1 - h 0 * (2 * t ^ 1 * 1) / 2 = G t - G 0 := by
      dsimp [G]
      ring
    rw [← he]
    simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub] using
      ((hf t ht).fun_sub ((hasDerivAt_id t).const_mul (G 0))).fun_sub
        ((((hasDerivAt_id t).fun_pow 2).const_mul (h 0)).div_const 2)
  have hends := ordFive_abs_sub_le (left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    (right_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hF hGbound
  have heq : F 1 - F (-1) = 2 * ((f 1 - f (-1)) / 2 - g 0) := by dsimp [F, G]; ring
  rw [heq, abs_mul] at hends
  norm_num at hends
  linarith

/-- The even combination in (e.five) differs from its value at zero
by at most a bound on the second derivative. -/
public theorem ordFive_even_interpolation {f g h : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt g (h t) t)
    (hh : ∀ t ∈ Icc (-1 : ℝ) 1, |h t| ≤ C) :
    |(f 1 + f (-1)) / 2 - f 0| ≤ C := by
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hC : 0 ≤ C := (abs_nonneg _).trans (hh 0 hzero)
  have hbound : ∀ t ∈ Icc (-1 : ℝ) 1, |g t - g 0| ≤ C := by
    intro t ht
    have ht' : |t - 0| ≤ 1 := by rw [sub_zero]; exact abs_le.mpr ht
    simpa only [mul_one] using
      (ordFive_abs_sub_le hzero ht hg hh).trans (mul_le_mul_of_nonneg_left ht' hC)
  let F := fun t => f t - g 0 * t
  have hF : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt F (g t - g 0) t := by
    intro t ht
    simpa only [F, mul_one, id_eq] using (hf t ht).fun_sub ((hasDerivAt_id t).const_mul (g 0))
  have hpos := ordFive_abs_sub_le hzero (right_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hF hbound
  have hneg := ordFive_abs_sub_le hzero (left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hF hbound
  have heq : 2 * ((f 1 + f (-1)) / 2 - f 0) = (F 1 - F 0) + (F (-1) - F 0) := by dsimp [F]; ring
  have ha := abs_add_le (F 1 - F 0) (F (-1) - F 0)
  rw [← heq, abs_mul] at ha
  norm_num at ha hpos hneg
  linarith

end Phi44.Proofs
