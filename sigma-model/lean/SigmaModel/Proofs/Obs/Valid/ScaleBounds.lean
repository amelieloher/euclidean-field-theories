module

public import SigmaModel.Statements.Obs.Scales
public import SigmaModel.Proofs.Loc.Score.Scales
public import SigmaModel.Proofs.Obs.Valid.ScaleCosts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar size estimates in L1016–L1021, L1090–L1102 and L1306–L1311. -/

public section

open Real Filter

namespace SigmaModel.ObsValid

open scoped Topology in
/-- Uniform scalar bounds at sufficiently large positive stiffness. -/
theorem scalar_bounds (s : ℕ) {P D K : ℝ} (hP : max 8 (2 * (s : ℝ) + 1) ≤ P)
    (hD : 2 * (s : ℝ) + 1 + P * s ≤ D) (hK : 1 ≤ K) :
    ∀ᶠ h : ℝ in atTop,
    K ≤ log h ∧
    K * (⌈log h ^ 2⌉₊ : ℝ) ^ s ≤ log h ^ P ∧
    K * (⌈log h ^ 2⌉₊ : ℝ) ^ s * (log h ^ P) ^ s * (log h ^ P / √h) ≤ 1 ∧
    K * log (2 / (log h ^ P / √h)) ≤ (⌈log h ^ 2⌉₊ : ℝ) ∧
    exp (-(⌈log h ^ 2⌉₊ : ℝ) / K) * K * h ^ s ≤ 1 ∧
    exp (-(log h ^ P) ^ (1 / 4 : ℝ)) * K * (⌈log h ^ 2⌉₊ : ℝ) ^ s * h ^ s ≤ 1 ∧
    K * (log (⌈log h ^ 2⌉₊ : ℝ) + 1) + K * (log h ^ P) ^ (1 / 4 : ℝ) ≤ log h ^ P ∧
    K * (⌈log h ^ 2⌉₊ : ℝ) ^ s * (log h ^ P) ^ s * (h ^ 3)⁻¹ ≤ log h ^ D / h ^ 3 ∧
    K * (⌈log h ^ 2⌉₊ : ℝ) ^ s * (log h ^ P) ^ s *
      (log h ^ D / h ^ 3) * h ^ 2 ≤ 1 := by
  have hp8 := (le_max_left _ _).trans hP
  have hpS := (le_max_right _ _).trans hP
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop
      (max (8 * K) (max (K * 2 ^ s) (K * (4 * (s : ℝ) + 1)))),
    LocScore.logPower_eventually_le (2 * (s : ℝ) + 1 + P * s + P)
      (a := 1 / 2) (ε := 1) (by norm_num) (by norm_num),
    LocScore.logPower_eventually_le (2 * (s : ℝ) + 1 + P * s + D)
      (a := 1) (ε := 1) (by norm_num) (by norm_num)] with h hh hl hs hd
  have hh0 : 0 < h := by linarith
  have htK := (le_max_left _ _).trans hl
  have ht : 1 ≤ log h := by linarith
  have hKt : K ≤ log h := by linarith
  have hc := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
  have htail := (le_max_right _ _).trans ((le_max_right _ _).trans hl)
  have hw := (window_budget ht (by linarith : 0 ≤ K) hc).trans
    (Real.rpow_le_rpow_of_exponent_le ht hpS)
  obtain ⟨hs', he, hd'⟩ := small_error_delta hh0 ht (by linarith) hc hD
    (by simpa only [one_mul] using hs) (by simpa only [one_mul, Real.rpow_one] using hd)
  obtain ⟨h₁, h₂⟩ := tails hh0 hK ht hKt htail hp8
  have hp : 1 ≤ log h ^ P := Real.one_le_rpow ht (by linarith)
  have hm : K * log (2 / (log h ^ P / √h)) ≤ (⌈log h ^ 2⌉₊ : ℝ) := by
    have hlog : log (2 / (log h ^ P / √h)) ≤ 1 + log h / 2 := by
      have hq : 2 / (log h ^ P / √h) ≤ 2 * √h := by
        rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * √h by positivity)]
      refine (log_le_log (by positivity) hq).trans ?_
      rw [log_mul (by norm_num) (by positivity), log_sqrt hh0.le]
      linarith [log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)]
    refine le_trans ?_ (Nat.le_ceil _)
    nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ K by linarith),
      mul_le_mul_of_nonneg_right hKt (show 0 ≤ log h by linarith)]
  exact ⟨hKt, hw, hs', hm, h₁, h₂, cost ht hK htK hp8, he, hd'⟩

end SigmaModel.ObsValid
