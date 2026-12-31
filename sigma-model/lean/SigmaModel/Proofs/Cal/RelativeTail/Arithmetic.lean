module

public import SigmaModel.Defs.Cal.Averages
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Elementary bounds for the long tail, P2:L5076–5081

A power is absorbed by an exponential, the tail of a power series with exponent at least two,
and the long lag at a finer strength in terms of the lag at the coarser one.
-/

public section

namespace SigmaModel.CalScalarRelativeTail

open SigmaModel.Cal

/-- A power times a decaying exponential is bounded. -/
theorem exists_rpow_mul_exp_le (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → x ^ a * Real.exp (-c * x) ≤ K := by
  rcases ha.eq_or_lt with rfl | ha'
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    rw [Real.rpow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  refine ⟨(a / c) ^ a, Real.rpow_pos_of_pos (div_pos ha' hc) _, fun x hx => ?_⟩
  have hy : c / a * x * Real.exp (-(c / a * x)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (c / a * x)]
  have h1 : x * Real.exp (-(c / a * x)) ≤ a / c := by
    have := mul_le_mul_of_nonneg_left hy (div_pos ha' hc).le
    have he : a / c * (c / a * x * Real.exp (-(c / a * x))) =
        x * Real.exp (-(c / a * x)) := by
      field_simp
    rwa [he, mul_one] at this
  have h2 := Real.rpow_le_rpow (mul_nonneg hx (Real.exp_pos _).le) h1 ha
  rw [Real.mul_rpow hx (Real.exp_pos _).le, ← Real.exp_mul] at h2
  have he : -(c / a * x) * a = -c * x := by field_simp
  rwa [he] at h2

private theorem sum_inv_sq_le (b : ℝ) (hb : 1 ≤ b) (n : ℕ) :
    ∑ t ∈ Finset.range n, ((b + t) ^ 2)⁻¹ ≤ 2 / b - 2 / (b + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hx : 1 ≤ b + n := le_add_of_le_of_nonneg hb (Nat.cast_nonneg _)
    have hstep : ((b + n) ^ 2)⁻¹ ≤ 2 / (b + n) - 2 / (b + n + 1) := by
      have he : 2 / (b + n) - 2 / (b + n + 1) = 2 / ((b + n) * (b + n + 1)) := by
        field_simp
        ring
      rw [he, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    rw [← add_assoc]
    linarith

/-- The tail of the series of `(b+t)^(-a)`. -/
theorem sum_rpow_neg_le (a b : ℝ) (ha : 2 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    ∑ t ∈ Finset.range n, (b + t) ^ (-a) ≤ 2 * b ^ (-(a - 1)) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have h1 : ∀ t : ℕ, (b + t) ^ (-a) ≤ ((b + t) ^ 2)⁻¹ * b ^ (-(a - 2)) := by
    intro t
    have hx : 0 < b + t := add_pos_of_pos_of_nonneg hb0 (Nat.cast_nonneg _)
    have he : (b + t) ^ (-a) = ((b + t) ^ 2)⁻¹ * (b + t) ^ (-(a - 2)) := by
      rw [← Real.rpow_two, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
      congr 1
      ring
    rw [he]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos hb0 (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (by linarith)
  refine (Finset.sum_le_sum fun t _ => h1 t).trans ?_
  rw [← Finset.sum_mul]
  have h2 : ∑ t ∈ Finset.range n, ((b + t) ^ 2)⁻¹ ≤ 2 / b :=
    (sum_inv_sq_le b hb n).trans (sub_le_self _ (by positivity))
  refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hb0.le _)).trans_eq ?_
  have he : b ^ (-(a - 1)) = b⁻¹ * b ^ (-(a - 2)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hb0]
    congr 1
    ring
  rw [he]
  ring

private theorem six_log_sq_le (y : ℝ) (hy : 1 ≤ y) : 6 * Real.log y ^ 2 ≤ 3 * y + 768 := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  set w := Real.sqrt (Real.sqrt y) with hw
  have hw0 : 0 < w := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hy0)
  have hw2 : w ^ 2 = Real.sqrt y := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hlog : Real.log w = Real.log y / 4 := by
    rw [hw, Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hy0.le]
    ring
  have h1 : Real.log y ≤ 4 * w := by
    linarith [Real.log_le_sub_one_of_pos hw0]
  have h2 : Real.log y ^ 2 ≤ 16 * Real.sqrt y := by
    have := pow_le_pow_left₀ (Real.log_nonneg hy) h1 2
    nlinarith
  have h3 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0.le
  nlinarith [sq_nonneg (Real.sqrt y - 16)]

/-- The multiplier of the long lag, depending only on the clock constant `K`. -/
noncomputable def lagFactor (K : ℝ) : ℝ := 24 * Real.log K ^ 2 + 779

theorem lagFactor_pos (K : ℝ) : 0 < lagFactor K := by
  unfold lagFactor
  positivity

/-- If `b' ≤ K² (b+t)`, a separation `d` of `lagFactor K` squared logarithms of `b` leaves
two long lags of `b'` in `d+t`. -/
theorem two_longLag_le (K b b' : ℝ) (t d : ℕ) (hK : 1 ≤ K) (hb : 1 ≤ b) (hb' : 0 ≤ b')
    (hbb : b' ≤ K ^ 2 * (b + t)) (hd : lagFactor K * logScale b ^ 2 ≤ d) :
    2 * longLag b' ≤ d + t := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  set y : ℝ := 1 + t / 3 with hy
  have hy1 : 1 ≤ y := le_add_of_nonneg_right (by positivity)
  have hmul : 2 + b' ≤ K ^ 2 * ((2 + b) * y) := by
    have h1 : 2 + b + t ≤ (2 + b) * y := by
      have : (0 : ℝ) ≤ t * (b - 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      rw [hy]
      nlinarith
    have h2 : 2 + b' ≤ K ^ 2 * (2 + b + t) := by
      have : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hK
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
  have hscale : logScale b' ≤ 2 * Real.log K + logScale b + Real.log y := by
    unfold logScale
    have h := Real.log_le_log (by linarith) hmul
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
    push_cast at h
    linarith
  have hscale' : 0 ≤ logScale b' := Real.log_nonneg (by linarith)
  have hone : 1 ≤ logScale b := by
    unfold logScale
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hsq : logScale b' ^ 2 ≤ 3 * ((2 * Real.log K) ^ 2 + logScale b ^ 2 + Real.log y ^ 2) := by
    refine (pow_le_pow_left₀ hscale' hscale 2).trans ?_
    nlinarith [sq_nonneg (2 * Real.log K - logScale b),
      sq_nonneg (2 * Real.log K - Real.log y), sq_nonneg (logScale b - Real.log y)]
  have hlag : (longLag b' : ℝ) ≤ logScale b' ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have hy6 := six_log_sq_le y hy1
  have hbsq : 1 ≤ logScale b ^ 2 := one_le_pow₀ hone
  have hfac : 24 * Real.log K ^ 2 + 6 * logScale b ^ 2 + 773 ≤ lagFactor K * logScale b ^ 2 := by
    unfold lagFactor
    nlinarith [mul_le_mul_of_nonneg_left hbsq (sq_nonneg (Real.log K))]
  have hreal : (2 * longLag b' : ℝ) ≤ d + t := by
    have h3 : 3 * y = t + 3 := by
      rw [hy]
      ring
    nlinarith
  exact_mod_cast hreal

end SigmaModel.CalScalarRelativeTail
