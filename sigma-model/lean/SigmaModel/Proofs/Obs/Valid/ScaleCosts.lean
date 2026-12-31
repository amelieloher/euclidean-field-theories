module

public import SigmaModel.Statements.Obs.Scales
public import SigmaModel.Proofs.Obs.Valid.ScalePowers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar size estimates in L1016–L1021, L1090–L1102 and L1306–L1311. -/

public section

open Real Filter

namespace SigmaModel.ObsValid

theorem log_window {t : ℝ} (ht : 1 ≤ t) :
    log (⌈t ^ 2⌉₊ : ℝ) ≤ 3 * t := by
  have hm : 0 < (⌈t ^ 2⌉₊ : ℝ) := lt_of_lt_of_le (by positivity) (window_bounds ht).1
  refine (log_le_log hm (window_bounds ht).2).trans ?_
  rw [log_mul (by norm_num) (by positivity), log_pow]
  norm_num
  linarith [log_le_sub_one_of_pos (show 0 < t by linarith),
    log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)]

theorem tails {h P K : ℝ} {s : ℕ} (hh : 0 < h) (hK : 1 ≤ K)
    (ht : 1 ≤ log h) (hKt : K ≤ log h) (htail : K * (4 * (s : ℝ) + 1) ≤ log h)
    (hP : 8 ≤ P) :
    exp (-(⌈log h ^ 2⌉₊ : ℝ) / K) * K * h ^ s ≤ 1 ∧
    exp (-(log h ^ P) ^ (1 / 4 : ℝ)) * K *
      (⌈log h ^ 2⌉₊ : ℝ) ^ s * h ^ s ≤ 1 := by
  have hK0 : 0 < K := by linarith
  have ht0 : 0 < log h := by linarith
  have hm := (window_bounds ht).1
  have hm0 : 0 < (⌈log h ^ 2⌉₊ : ℝ) := lt_of_lt_of_le (by positivity) hm
  have hlogK : log K ≤ log h := by linarith [log_le_sub_one_of_pos hK0]
  have hlogM := log_window ht
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hbig : (4 * (s : ℝ) + 1) * log h ≤ (⌈log h ^ 2⌉₊ : ℝ) / K := by
    rw [le_div_iff₀ hK0]
    nlinarith [mul_le_mul_of_nonneg_right htail ht0.le]
  have hp : log h ^ 2 ≤ (log h ^ P) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul ht0.le, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le ht
    norm_num
    linarith
  have hp' : (4 * (s : ℝ) + 1) * log h ≤ (log h ^ P) ^ (1 / 4 : ℝ) := by
    refine le_trans ?_ hp
    have hcoeff := mul_le_mul_of_nonneg_right hK (show 0 ≤ 4 * (s : ℝ) + 1 by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (show 4 * (s : ℝ) + 1 ≤ log h by nlinarith)
      ht0.le]
  constructor
  · apply (Real.log_le_log_iff (by positivity) (by norm_num : 0 < (1 : ℝ))).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) hK0.ne',
      log_exp, log_pow, log_one]
    rw [neg_div]
    nlinarith only [hbig, hlogK, mul_nonneg hs0 ht0.le]
  · apply (Real.log_le_log_iff (by positivity) (by norm_num : 0 < (1 : ℝ))).mp
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) hK0.ne', log_exp, log_pow, log_pow, log_one]
    nlinarith [mul_le_mul_of_nonneg_left hlogM (Nat.cast_nonneg (α := ℝ) s)]

theorem cost {t P K : ℝ} (ht : 1 ≤ t) (hK : 1 ≤ K) (htK : 8 * K ≤ t)
    (hP : 8 ≤ P) :
    K * (log (⌈t ^ 2⌉₊ : ℝ) + 1) + K * (t ^ P) ^ (1 / 4 : ℝ) ≤ t ^ P := by
  have ht0 : 0 < t := by linarith
  have hp : t ^ 2 ≤ t ^ P := by
    rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le ht
    norm_num
    linarith
  have hp' : t * (t ^ P) ^ (1 / 4 : ℝ) ≤ t ^ P := by
    rw [← Real.rpow_mul ht0.le]
    calc
      t * t ^ (P * (1 / 4 : ℝ)) = t ^ (1 + P * (1 / 4 : ℝ)) := by
        rw [Real.rpow_add ht0, Real.rpow_one]
      _ ≤ t ^ P := Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have h₁ : K * (log (⌈t ^ 2⌉₊ : ℝ) + 1) ≤ t ^ P / 2 := by
    have h := log_window ht
    nlinarith [mul_le_mul_of_nonneg_left (show log (⌈t ^ 2⌉₊ : ℝ) + 1 ≤ 4 * t by
      linarith) (show 0 ≤ K by linarith), mul_le_mul_of_nonneg_right htK ht0.le]
  have h₂ : K * (t ^ P) ^ (1 / 4 : ℝ) ≤ t ^ P / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 2 * K ≤ t by linarith)
      (show 0 ≤ (t ^ P) ^ (1 / 4 : ℝ) by positivity)]
  linarith


end SigmaModel.ObsValid
