module

public import SigmaModel.Defs.Cal.Averages
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Numerical thresholds for `CalScalarBump`

The lags `⌈log²(2+b)⌉` and `⌈2 log²(2+b)⌉` of P2:L4980–4993 against `b`, `√b` and powers of
`b`.
-/

public section

namespace SigmaModel.CalScalarBump

open Filter Real SigmaModel.Cal
open scoped Topology

theorem tendsto_logScale : Tendsto logScale atTop atTop :=
  tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 2 tendsto_id)

theorem tendsto_logsq_div : Tendsto (fun b : ℝ => logScale b ^ 2 / b) atTop (𝓝 0) := by
  have h := (tendsto_pow_log_div_mul_add_atTop 1 (-2) 2 one_ne_zero).comp
    (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_id)
  refine h.congr fun b => ?_
  simp only [Function.comp_apply, id_eq, logScale]
  congr 1
  ring

theorem eventually_logsq_le {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, logScale b ^ 2 + C ≤ δ * b := by
  filter_upwards [tendsto_logsq_div.eventually_le_const (half_pos hδ),
    eventually_ge_atTop (2 * C / δ), eventually_gt_atTop 0] with b h1 h2 h3
  rw [div_le_iff₀ h3] at h1
  rw [div_le_iff₀ hδ] at h2
  linarith

theorem tendsto_lag_noise :
    Tendsto (fun b : ℝ => (logScale b ^ 2 + 1) * (√b)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => 4 * (logScale √b ^ 2 / √b) + (√b)⁻¹) atTop (𝓝 0) := by
    have h := ((tendsto_logsq_div.comp tendsto_sqrt_atTop).const_mul 4).add
      (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop)
    rwa [mul_zero, add_zero] at h
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 0] with b hb
    exact mul_nonneg (by positivity) (inv_nonneg.2 (sqrt_nonneg _))
  filter_upwards [eventually_ge_atTop 0] with b hb
  have hs : 0 ≤ √b := sqrt_nonneg _
  have hle : logScale b ≤ 2 * logScale √b := by
    unfold logScale
    have h : log (2 + b) ≤ log ((2 + √b) ^ 2) :=
      log_le_log (by linarith) (by nlinarith [sq_sqrt hb])
    rwa [log_pow, Nat.cast_ofNat] at h
  have h0 : 0 ≤ logScale b := log_nonneg (by linarith)
  have hsq : logScale b ^ 2 ≤ 4 * logScale √b ^ 2 :=
    (pow_le_pow_left₀ h0 hle 2).trans_eq (by ring)
  calc (logScale b ^ 2 + 1) * (√b)⁻¹
      ≤ (4 * logScale √b ^ 2 + 1) * (√b)⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hs)
    _ = _ := by ring

theorem longLag_le (b : ℝ) : (longLag b : ℝ) ≤ logScale b ^ 2 + 1 :=
  (Nat.ceil_lt_add_one (sq_nonneg _)).le

theorem bumpLag_le (b : ℝ) : (bumpLag b : ℝ) ≤ 2 * logScale b ^ 2 + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

theorem longLag_pos {b : ℝ} (hb : 0 ≤ b) : 0 < longLag b := by
  refine Nat.ceil_pos.2 (pow_pos ?_ 2)
  exact log_pos (by linarith)

theorem longLag_le_bumpLag (b : ℝ) : longLag b ≤ bumpLag b :=
  Nat.ceil_mono (by nlinarith [sq_nonneg (logScale b)])

theorem lag_gap (b : ℝ) : logScale b ^ 2 - 1 ≤ (bumpLag b : ℝ) - longLag b := by
  have h1 : 2 * logScale b ^ 2 ≤ (bumpLag b : ℝ) := Nat.le_ceil _
  have h2 := longLag_le b
  linarith

/-- The squared weights after the extra averages beat every power of `b`. -/
theorem eventually_gain {a A P M : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∀ᶠ b : ℝ in atTop, ∀ m : ℕ, logScale b ^ 2 - 1 ≤ (m : ℝ) →
      (√(A * b ^ P * (1/2 : ℝ) ^ m)) ^ a ≤ b ^ (-M) := by
  set c : ℝ := a * log 2 / 2 with hc
  have hc0 : 0 < c := by
    have := log_pos (one_lt_two (α := ℝ))
    positivity
  set K : ℝ := a * (log A + log 2) / 2 with hK
  set Q : ℝ := |a * P / 2 + M| with hQ
  filter_upwards [eventually_ge_atTop 1, tendsto_logScale.eventually_ge_atTop 1,
    tendsto_logScale.eventually_ge_atTop ((|K| + Q) / c)] with b hb h1 h2 m hm
  have hb0 : 0 < b := by linarith
  set L := logScale b with hL
  have hlb : log b ≤ L := log_le_log hb0 (by linarith)
  have hlb0 : 0 ≤ log b := log_nonneg hb
  have hpos : 0 < A * b ^ P * (1/2 : ℝ) ^ m := by
    have := rpow_pos_of_pos hb0 P
    positivity
  have hkey : K + (a * P / 2 + M) * log b ≤ c * L ^ 2 := by
    have h3 : (a * P / 2 + M) * log b ≤ Q * L :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hlb0).trans
        (mul_le_mul_of_nonneg_left hlb (abs_nonneg _))
    have h4 : |K| + Q ≤ L * c := (div_le_iff₀ hc0).1 h2
    have h5 : (|K| + Q) * L ≤ L * c * L :=
      mul_le_mul_of_nonneg_right h4 (by linarith)
    have h6 : |K| ≤ |K| * L := le_mul_of_one_le_right (abs_nonneg _) h1
    nlinarith [le_abs_self K]
  have hlog : log (A * b ^ P * (1/2 : ℝ) ^ m) = log A + P * log b - m * log 2 := by
    have hbP := rpow_pos_of_pos hb0 P
    rw [log_mul (mul_pos hA hbP).ne' (by positivity), log_mul hA.ne' hbP.ne', log_rpow hb0,
      log_pow, one_div, log_inv]
    ring
  rw [sqrt_eq_rpow, ← rpow_mul hpos.le, rpow_def_of_pos hpos, hlog, rpow_def_of_pos hb0,
    exp_le_exp]
  have hm' : (L ^ 2 - 1) * log 2 ≤ m * log 2 :=
    mul_le_mul_of_nonneg_right hm (log_nonneg one_le_two)
  have h7 : a / 2 * ((L ^ 2 - 1) * log 2) ≤ a / 2 * (m * log 2) :=
    mul_le_mul_of_nonneg_left hm' (by positivity)
  have e1 : c * L ^ 2 = a / 2 * ((L ^ 2 - 1) * log 2) + a * log 2 / 2 := by
    rw [hc]
    ring
  have e2 : K = a / 2 * log A + a * log 2 / 2 := by
    rw [hK]
    ring
  nlinarith

end SigmaModel.CalScalarBump
