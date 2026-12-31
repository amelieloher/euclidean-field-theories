module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! Scalar thresholds in the choice of tests for `ClockPasses`, P2:L1141, L1156–1164, L1475. -/

public section

namespace SigmaModel.ClockPasses

/-- A fixed multiple of a positive real power is at most a prescribed positive budget
on a sufficiently small positive interval. -/
theorem exists_mul_rpow_le (c : ℝ) {a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, 0 ≤ x → x ≤ x₀ → c * x^a ≤ e := by
  let C := max 1 c
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let x₀ := (e/C)^(1/a)
  have heC := div_pos he hC
  have hx₀ : 0 < x₀ := Real.rpow_pos_of_pos heC _
  refine ⟨x₀, hx₀, fun x hx hxx => ?_⟩
  have hpow : x₀^a = e/C := by
    dsimp [x₀]
    rw [← Real.rpow_mul heC.le, one_div_mul_cancel ha.ne', Real.rpow_one]
  calc
    c * x^a ≤ C * x^a := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx _)
    _ ≤ C * x₀^a := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxx ha.le) hC.le
    _ = e := by rw [hpow, mul_comm, div_mul_cancel₀ _ hC.ne']

/-- The linear bound in the failure estimate beats each square-root scale at small δ. -/
theorem mul_lt_sqrt_scale {C s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hsmall : C^2*δ ≤ s) : C*δ < Real.sqrt (2*s*δ) := by
  have hsq : (C*δ)^2 < 2*s*δ := by
    nlinarith only [mul_le_mul_of_nonneg_right hsmall hδ.le, mul_pos hs hδ]
  have hroot := Real.sqrt_lt_sqrt (sq_nonneg (C*δ)) hsq
  rw [Real.sqrt_sq_eq_abs] at hroot
  exact (le_abs_self _).trans_lt hroot

end SigmaModel.ClockPasses
