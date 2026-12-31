module

public import SigmaModel.Statements.Loc.Derivatives
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Scale estimates for `LocDerivativeNear` (L2976–L3008). -/

public section

open Filter

namespace SigmaModel.LocNear

theorem log_bounded_by_strength (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ b : ℝ in atTop, Real.log b ^ k ≤ a * b := by
  have h := Real.isLittleO_pow_exp_atTop (n := k) |>.def ha
  filter_upwards [Real.tendsto_log_atTop.eventually h, eventually_ge_atTop (1 : ℝ)] with b hb h1
  rw [Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg h1) _),
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_log (zero_lt_one.trans_le h1)] at hb
  exact hb

theorem sigma_le_two_log {n : ℕ} {s : StepScales n} {i : ℕ} {b B : ℝ}
    (hb : s.InRange i b) (hB : s.InRange i B) (hb' : Real.exp (1 + Real.log 4) ≤ b)
    (hB' : 0 < B) : 1 + Real.log B ≤ 2 * Real.log b := by
  have hbpos := (Real.exp_pos _).trans_le hb'
  have hcomp : B ≤ 4 * b := by linarith [hb.1, hB.2]
  have hs := Real.log_le_log (Real.exp_pos _) hb'
  rw [Real.log_exp] at hs
  have h := Real.log_le_log hB' hcomp
  rw [Real.log_mul (by norm_num) hbpos.ne'] at h
  linarith

theorem absorb_polynomial {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (A : ℝ) {p : ℕ}
    (hp : 2 ≤ p) :
    ∀ᶠ b : ℝ in atTop,
      C * b ^ A * Real.exp (-a * Real.log b ^ p) ≤ Real.exp (-(a / 2) * Real.log b ^ p) := by
  have hlarge (b : ℝ) (hb : Real.exp (max 1 (2 * (|A| + |Real.log C|) / a)) ≤ b) :
      C * b ^ A * Real.exp (-a * Real.log b ^ p) ≤ Real.exp (-(a / 2) * Real.log b ^ p) := by
    have hb0 := (Real.exp_pos _).trans_le hb
    have hs := Real.log_le_log (Real.exp_pos _) hb
    rw [Real.log_exp, max_le_iff] at hs
    have hexp : (a / 2) * (Real.log b) ^ 2 ≤ (a / 2) * Real.log b ^ p :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.1 hp) (by positivity)
    have hlin : |A| + |Real.log C| ≤ (a / 2) * Real.log b := by
      have := (div_le_iff₀ ha).mp hs.2
      linarith
    have hlin' : (|A| + |Real.log C|) * Real.log b ≤ (a / 2) * Real.log b ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hlin (zero_le_one.trans hs.1)]
    have hlog : Real.log C + A * Real.log b ≤ (a / 2) * Real.log b ^ p := by
      have h1 := mul_le_mul_of_nonneg_right (le_abs_self A) (zero_le_one.trans hs.1)
      have h2 := mul_le_mul_of_nonneg_left hs.1 (abs_nonneg (Real.log C))
      linarith [le_abs_self (Real.log C)]
    rw [← Real.exp_log hC, Real.rpow_def_of_pos hb0, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    linarith
  exact (eventually_ge_atTop _).mono hlarge

theorem cube_error_absorbed {C : ℝ} (hC : 0 < C) (E : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ r : ℕ, r ≤ 7 →
      r * (C * b ^ E) * Real.exp (-(Real.log b) ^ 10) +
        2 ^ r * Real.exp (-b) / (Real.exp (-(Real.log b) ^ 10)) ^ r ≤
      2 * Real.exp (-(1 / 2 : ℝ) * Real.log b ^ 9) := by
  have h₁ := absorb_polynomial (show 0 < (1 : ℝ) by norm_num)
    (mul_pos (show 0 < (7 : ℝ) by norm_num) hC) E (show 2 ≤ 10 by decide)
  have h₂ := log_bounded_by_strength 10 (show 0 < (1 / 16 : ℝ) by norm_num)
  have h₃ := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  filter_upwards [h₁, h₂, h₃, eventually_ge_atTop (32 : ℝ)] with b h₁ h₂ h₃ hb r hr
  have hb0 : 0 < b := by linarith
  have hr' : (r : ℝ) ≤ 7 := by exact_mod_cast hr
  have hs : Real.log b ^ 9 ≤ Real.log b ^ 10 := pow_le_pow_right₀ h₃ (by decide)
  have hpos : 0 ≤ Real.log b ^ 10 := by positivity
  have h54 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    linarith
  have ha : r * (C * b ^ E) * Real.exp (-(Real.log b) ^ 10) ≤
      Real.exp (-(1 / 2 : ℝ) * Real.log b ^ 9) := by
    calc
      _ ≤ (7 * C) * b ^ E * Real.exp (-1 * Real.log b ^ 10) := by
        rw [neg_one_mul, mul_assoc (7 : ℝ) C]
        gcongr
      _ ≤ Real.exp (-(1 / 2 : ℝ) * Real.log b ^ 10) := by simpa only [one_div] using h₁
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hx : (2 : ℝ) ^ r * Real.exp (-b) / Real.exp (-(Real.log b) ^ 10) ^ r ≤
      Real.exp (-(1 / 2 : ℝ) * Real.log b ^ 9) := by
    rw [← Real.exp_log (show 0 < (2 : ℝ) by norm_num), ← Real.exp_nat_mul, ← Real.exp_add,
      ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
    have hh1 := mul_le_mul hr' h54 (Real.log_nonneg (by norm_num)) (by norm_num : (0 : ℝ) ≤ 7)
    have hh2 := mul_le_mul_of_nonneg_right hr' hpos
    rw [Real.exp_log (show 0 < (2 : ℝ) by norm_num)]
    nlinarith
  linarith

theorem sigma_decay {b sig a : ℝ} {p : ℕ} (ha : 0 ≤ a) (hsig : 0 ≤ sig)
    (h : sig ≤ 2 * Real.log b) :
    Real.exp (-a * Real.log b ^ p) ≤ Real.exp (-(a / (2 : ℝ) ^ p) * sig ^ p) := by
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hh := pow_le_pow_left₀ hsig h p
  rw [mul_pow] at hh
  have ht := mul_le_mul_of_nonneg_left hh ha
  simpa only [mul_assoc, mul_left_comm, mul_comm] using ht

end SigmaModel.LocNear
