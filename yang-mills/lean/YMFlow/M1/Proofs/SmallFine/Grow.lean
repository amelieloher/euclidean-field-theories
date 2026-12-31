module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# SmallFine, helper: the asymptotics of "α large" in the variable `x = log α` (note:1509-1513)
-/

@[expose] public section

namespace YMFlow.M1.SmallFine

open Filter Topology

/-- `x^{D+2} ≤ c exp((log x)²)` for large `x`. -/
theorem ev_tau (c D : ℝ) (hc : 0 < c) (hD : 0 ≤ D) :
    ∀ᶠ x : ℝ in atTop, x ^ (D + 2) ≤ c * Real.exp (Real.log x ^ 2) := by
  set M : ℝ := D + 3 + |Real.log c| with hM
  refine Filter.eventually_atTop.2 ⟨Real.exp M, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hu : M ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hM1 : 1 ≤ M := by have := abs_nonneg (Real.log c); linarith
  have hu1 : 1 ≤ Real.log x := hM1.trans hu
  rw [Real.rpow_def_of_pos hx0, show c * Real.exp (Real.log x ^ 2) =
    Real.exp (Real.log c + Real.log x ^ 2) by rw [Real.exp_add, Real.exp_log hc]]
  refine Real.exp_le_exp.2 ?_
  have h1 : (D + 3 + |Real.log c|) * Real.log x ≤ Real.log x ^ 2 := by nlinarith
  have h2 := neg_abs_le (Real.log c)
  nlinarith [abs_nonneg (Real.log c)]

/-- The union bound is at most `exp(-x^{D+1})` for large `x`. -/
theorem ev_grow (Kp C c' D : ℝ) (hKp : 0 ≤ Kp) (hc' : 0 < c') (hD : 0 ≤ D) :
    ∀ᶠ x : ℝ in atTop, Kp * x ^ (4 * D) * Real.exp (C * x) * Real.exp (-(c' * x ^ (2 * D + 4))) ≤
      Real.exp (-(x ^ (D + 1))) := by
  set M : ℝ := Kp + 4 * D + |C| + 1 with hM
  have hev : ∀ᶠ x : ℝ in atTop, M / c' ≤ x ^ (D + 3) :=
    (tendsto_rpow_atTop (show 0 < D + 3 by linarith)).eventually_ge_atTop _
  filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have h1 : x ^ (4 * D) ≤ Real.exp (4 * D * x) := by
    rw [Real.rpow_def_of_pos hx0, mul_comm]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.log_le_self hx0.le) (by linarith))
  have h2 : Kp ≤ Real.exp Kp := by linarith [Real.add_one_le_exp Kp]
  have h3 : Kp * x ^ (4 * D) ≤ Real.exp (Kp + 4 * D * x) := by
    rw [Real.exp_add]
    exact mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le
  have hx1' : x ≤ x ^ (D + 1) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (D + 1) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hT : x ^ (2 * D + 4) = x ^ (D + 1) * x ^ (D + 3) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have hxD : 1 ≤ x ^ (D + 1) := Real.one_le_rpow hx1 (by linarith)
  have hmain : Kp + 4 * D * x + C * x + x ^ (D + 1) ≤ c' * x ^ (2 * D + 4) := by
    have h4 : M ≤ c' * x ^ (D + 3) := by rwa [div_le_iff₀ hc', mul_comm] at hx
    have h5 : Kp + 4 * D * x + C * x + x ^ (D + 1) ≤ M * x ^ (D + 1) := by
      have : C * x ≤ |C| * x := mul_le_mul_of_nonneg_right (le_abs_self C) hx0.le
      nlinarith [abs_nonneg C]
    calc _ ≤ M * x ^ (D + 1) := h5
      _ ≤ (c' * x ^ (D + 3)) * x ^ (D + 1) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = c' * x ^ (2 * D + 4) := by rw [hT]; ring
  calc Kp * x ^ (4 * D) * Real.exp (C * x) * Real.exp (-(c' * x ^ (2 * D + 4)))
      ≤ Real.exp (Kp + 4 * D * x) * Real.exp (C * x) * Real.exp (-(c' * x ^ (2 * D + 4))) := by
        gcongr
    _ = Real.exp ((Kp + 4 * D * x) + C * x + -(c' * x ^ (2 * D + 4))) := by
        simp only [Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

end YMFlow.M1.SmallFine
