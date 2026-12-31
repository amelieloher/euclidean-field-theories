module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mean: the asymptotics for `α → ∞`

`(log α)^{D+3}` is `o(α)`, and `A + B log α + 5 (log α)^{D+3} ≤ c' exp(2 (log log α)²)` for large `α`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M1.Mean

theorem tendsto_loglog : Tendsto (fun α : ℝ => Real.log (Real.log α)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem eventually_exp_le {c' B D : ℝ} (hc : 0 < c') (hD : 0 ≤ D) :
    ∀ᶠ y : ℝ in atTop, B * Real.exp ((D + 3) * y) ≤ c' * Real.exp (2 * y ^ 2) := by
  have h1 : Tendsto (fun y : ℝ => Real.exp (y ^ 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_pow_atTop two_ne_zero)
  filter_upwards [h1.eventually_ge_atTop (B / c'), eventually_ge_atTop (D + 3)] with y hy hyD
  have hy0 : 0 ≤ y := by linarith
  have h2 : (D + 3) * y ≤ y ^ 2 := by nlinarith
  have h3 : Real.exp ((D + 3) * y) ≤ Real.exp (y ^ 2) := Real.exp_le_exp.2 h2
  have h4 : B ≤ c' * Real.exp (y ^ 2) := by
    have := (div_le_iff₀ hc).1 hy
    linarith
  calc B * Real.exp ((D + 3) * y) ≤ c' * Real.exp (y ^ 2) * Real.exp (y ^ 2) := by
        by_cases hB : 0 ≤ B
        · calc B * Real.exp ((D + 3) * y) ≤ B * Real.exp (y ^ 2) := mul_le_mul_of_nonneg_left h3 hB
            _ ≤ c' * Real.exp (y ^ 2) * Real.exp (y ^ 2) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
        · have : B * Real.exp ((D + 3) * y) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
          have : 0 ≤ c' * Real.exp (y ^ 2) * Real.exp (y ^ 2) := by positivity
          linarith
    _ = c' * Real.exp (2 * y ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem eventually_poly {c' A0 A1 D : ℝ} (hc : 0 < c') (hD : 0 ≤ D) :
    ∀ᶠ α : ℝ in atTop, A0 + A1 * Real.log α + 5 * Real.log α ^ (D + 3) ≤
      c' * Real.exp (2 * Real.log (Real.log α) ^ 2) := by
  have h := tendsto_loglog.eventually (eventually_exp_le (B := |A0| + |A1| + 5) hc hD)
  filter_upwards [h, eventually_gt_atTop (Real.exp 1)] with α hα hα1
  have hα0 : 1 < α := lt_of_le_of_lt (Real.one_le_exp (by norm_num)) hα1
  have hlog : 0 < Real.log α := Real.log_pos hα0
  have hlog1 : 1 < Real.log α := by
    have := Real.log_lt_log (Real.exp_pos 1) hα1
    simpa using this
  set y := Real.log (Real.log α) with hy
  have hy0 : 0 ≤ y := Real.log_nonneg hlog1.le
  have hexp : Real.exp y = Real.log α := Real.exp_log hlog
  have hpow : Real.log α ^ (D + 3) = Real.exp ((D + 3) * y) := by
    rw [Real.rpow_def_of_pos hlog, mul_comm]
  have h1 : Real.exp y ≤ Real.exp ((D + 3) * y) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : 1 ≤ Real.exp ((D + 3) * y) := Real.one_le_exp (by nlinarith)
  rw [hpow]
  rw [← hexp] at *
  have hA0 : A0 ≤ |A0| := le_abs_self _
  have hA1 : A1 * Real.exp y ≤ |A1| * Real.exp ((D + 3) * y) :=
    (mul_le_mul (le_abs_self _) h1 (Real.exp_pos _).le (abs_nonneg _))
  have hA0' : A0 ≤ |A0| * Real.exp ((D + 3) * y) :=
    hA0.trans (le_mul_of_one_le_right (abs_nonneg _) h2)
  nlinarith

theorem eventually_side {D a b : ℝ} (hb : 0 < b) :
    ∀ᶠ α : ℝ in atTop, a + 4 * Real.log α + 2 * Real.log α ^ (D + 3) ≤ b * α := by
  have h1 : (fun x : ℝ => Real.log x ^ (D + 3)) =o[atTop] fun x : ℝ => x := by
    simpa using isLittleO_log_rpow_rpow_atTop (D + 3) (s := 1) one_pos
  have h2 : (fun x : ℝ => Real.log x) =o[atTop] fun x : ℝ => x := by
    simpa using isLittleO_log_rpow_rpow_atTop (1 : ℝ) (s := 1) one_pos
  have e1 := h1.def (c := b / 8) (by positivity)
  have e2 := h2.def (c := b / 16) (by positivity)
  filter_upwards [e1, e2, eventually_gt_atTop (max 1 (4 * |a| / b)), eventually_gt_atTop (Real.exp 1)]
    with α hα1 hα2 hα3 hα4
  have hα0 : 1 < α := lt_of_le_of_lt (le_max_left _ _) hα3
  have hlog : 0 < Real.log α := Real.log_pos hα0
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _), Real.norm_of_nonneg (by linarith)] at hα1
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (by linarith)] at hα2
  have h3 : 4 * |a| / b < α := lt_of_le_of_lt (le_max_right _ _) hα3
  have h4 : |a| ≤ b * α / 4 := by
    rw [div_lt_iff₀ hb] at h3; linarith
  have := le_abs_self a
  nlinarith

end YMFlow.M1.Mean
