module

public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cosine remainders for the fourth-order estimate

The fourth-order bound is the Taylor estimate in paper line 1676.
-/

open Finset
open scoped ContDiff

namespace Phi44.Proofs.JContract2

private theorem cos_remainder (n : ℕ) {x : ℝ} (hx : 0 < x) :
    |Real.cos x - ∑ i ∈ range (n + 1), ((i.factorial : ℝ)⁻¹ * x^i) *
        iteratedDeriv i Real.cos 0| ≤ x^(n+1) / n.factorial := by
  have hc : ContDiffOn ℝ (n + 1 : ℕ) Real.cos (Set.Icc 0 x) :=
    Real.contDiff_cos.contDiffOn
  have h := taylor_mean_remainder_bound (n := n) (C := 1) hx.le hc
    (Set.right_mem_Icc.mpr hx.le) (fun y hy => by
      rw [Real.iteratedDerivWithin_cos_Icc n.succ hx hy, Real.norm_eq_abs]
      exact Real.abs_iteratedDeriv_cos_le_one _ y)
  rw [Real.norm_eq_abs, sub_zero, one_mul] at h
  convert h using 3
  rw [taylor_within_apply]
  apply sum_congr rfl
  intro i _
  rw [Real.iteratedDerivWithin_cos_Icc i hx (Set.left_mem_Icc.mpr hx.le)]
  simp only [sub_zero, smul_eq_mul]

/-- Fourth-order remainder after the constant and quadratic terms of cosine. -/
public theorem cos_fourth (x : ℝ) : |Real.cos x - 1 + x^2 / 2| ≤ x^4 / 6 := by
  suffices hh : ∀ y : ℝ, 0 < y → |Real.cos y - 1 + y^2 / 2| ≤ y^4 / 6 by
    rcases lt_trichotomy x 0 with hn | rfl | hp
    · simpa only [Real.cos_neg, Even.neg_pow (by decide : Even 2),
        Even.neg_pow (by decide : Even 4)] using hh (-x) (neg_pos.mpr hn)
    · norm_num
    · exact hh _ hp
  intro y hy
  have h := cos_remainder 3 hy
  simp only [sum_range_succ, sum_range_zero, zero_add, iteratedDeriv_zero, iteratedDeriv_one,
    Real.deriv_cos, Real.iteratedDeriv_add_one_cos, Real.iteratedDeriv_add_one_sin, Real.cos_zero, Real.sin_zero] at h
  convert h using 2
  all_goals (norm_num <;> ring)

/-- The quadratic bound follows from the double-angle formula and the bound on sine. -/
public theorem one_sub_cos (x : ℝ) : |1 - Real.cos x| ≤ x^2 / 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),
    show x = 2 * (x / 2) by ring, Real.cos_two_mul]
  have hsin := (Real.abs_sin_le_abs (x := x / 2))
  have h := pow_le_pow_left₀ (abs_nonneg _) hsin 2
  rw [sq_abs, sq_abs] at h
  nlinarith only [h, Real.sin_sq_add_cos_sq (x / 2)]

/-- The remainder for a product of cosines. -/
public theorem prod_cos_fourth {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    |(∏ i ∈ s, Real.cos (u i)) - 1 + (∑ i ∈ s, u i ^ 2) / 2| ≤
      (∑ i ∈ s, u i ^ 2)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    let a := Real.cos (u i)
    let B := ∏ j ∈ s, Real.cos (u j)
    let A := u i ^ 2
    let S := ∑ j ∈ s, u j ^ 2
    have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
    have hA : 0 ≤ A := sq_nonneg _
    have ha : |a| ≤ 1 := Real.abs_cos_le_one _
    have he : |1 - a| ≤ A / 2 := one_sub_cos _
    have hfour : |a - 1 + A / 2| ≤ A^2 / 6 :=
      (cos_fourth (u i)).trans_eq (by dsimp only [A]; ring)
    change |a * B - 1 + (A + S) / 2| ≤ (A + S)^2
    rw [show a * B - 1 + (A + S) / 2 =
      (a - 1 + A / 2) + a * (B - 1 + S / 2) + (1 - a) * (S / 2) by ring]
    refine ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ S / 2 by positivity)]
    have hmid := mul_le_mul ha ih (abs_nonneg _) zero_le_one
    have hend := mul_le_mul_of_nonneg_right he (show 0 ≤ S / 2 by positivity)
    nlinarith only [hfour, hmid, hend, sq_nonneg A, mul_nonneg hA hS]

/-- Uniform replacement of powers of distance by an exponential weight. -/
public theorem pow_le_weight {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (k : ℕ) :
    d^k ≤ (k.factorial : ℝ) / r^k * Real.exp (r*d) := by
  have h := Real.pow_div_factorial_le_exp (x := r * d) (mul_nonneg hr.le hd) k
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr _)]
  simpa only [mul_comm] using h

end Phi44.Proofs.JContract2
