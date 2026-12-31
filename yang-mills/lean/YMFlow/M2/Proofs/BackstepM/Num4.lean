module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# BackstepM, helper: the numbers of Step 4

"The complement of `𝒰` contributes at most `C β_m^C exp(-c(log β_m)^4/p)`" and "this is smaller than every power of
`β_m^{-1}`" (12:184-188): for `c > 0` and `b ≥ 2`, `C x^a exp(-c (log x)^b) ≤ x^{-v}` for large `x`, whatever
`C`, `a` and `v`.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open Filter Real

/-- `C x^a e^{-c (log x)^b} ≤ x^{-v}` for large `x` (`c > 0`, `b ≥ 2`). -/
theorem ev_exp_logpow_small (C a v : ℝ) {c : ℝ} (hc : 0 < c) {b : ℕ} (hb : 2 ≤ b) :
    ∀ᶠ x : ℝ in atTop, C * x ^ a * Real.exp (-(c * Real.log x ^ b)) ≤ x ^ (-v) := by
  set L₀ : ℝ := max 1 ((|a + v| + |C| + 1) / c) with hL₀
  have hL : ∀ᶠ x : ℝ in atTop, L₀ ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hL, eventually_gt_atTop 0] with x hx hx0
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hx
  have hL2 : (|a + v| + |C| + 1) / c ≤ L := (le_max_right _ _).trans hx
  have hcL : |a + v| + |C| + 1 ≤ c * L := by
    rw [div_le_iff₀ hc] at hL2
    linarith
  have hLb : L ^ 2 ≤ L ^ b := pow_le_pow_right₀ hL1 hb
  have hkey : |C| + 1 ≤ c * L ^ b - (a + v) * L := by
    have h1 : c * L ^ 2 ≤ c * L ^ b := mul_le_mul_of_nonneg_left hLb hc.le
    have h2 : (|a + v| + |C| + 1) * L ≤ c * L * L :=
      mul_le_mul_of_nonneg_right hcL (by linarith)
    have h3 : (a + v) * L ≤ |a + v| * L :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have h4 : |C| + 1 ≤ (|C| + 1) * L := le_mul_of_one_le_right (by positivity) hL1
    nlinarith
  have hexp : C ≤ Real.exp (c * L ^ b - (a + v) * L) := by
    have := Real.add_one_le_exp (c * L ^ b - (a + v) * L)
    have := le_abs_self C
    linarith
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0, ← hLdef]
  calc C * Real.exp (L * a) * Real.exp (-(c * L ^ b))
      ≤ Real.exp (c * L ^ b - (a + v) * L) * Real.exp (L * a) * Real.exp (-(c * L ^ b)) := by
        gcongr
    _ = Real.exp (L * -v) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

end YMFlow.M2.Proofs.BackstepM
