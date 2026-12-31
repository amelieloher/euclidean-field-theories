module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exponential weight perturbations for P2:L1602, L1645–1648. -/

public section

namespace SigmaModel.CompactFlow

/-- Perturbing an exponential weight costs at most the positive exponential
error times the absolute increment. -/
theorem exp_mul_le_add_abs {u r : ℝ} (h : |u| ≤ r) (d : ℝ) :
    Real.exp u * d ≤ d + (Real.exp r - 1) * |d| := by
  have hu := abs_le.mp h
  have hb : |Real.exp u - 1| ≤ Real.exp r - 1 := by
    apply abs_le.mpr
    constructor
    · linarith [Real.add_one_le_exp u, Real.add_one_le_exp r, hu.1]
    · linarith [Real.exp_le_exp.mpr hu.2]
  calc
    Real.exp u * d = d + (Real.exp u - 1) * d := by ring
    _ ≤ d + |(Real.exp u - 1) * d| := by
      exact add_le_add (le_refl d) (le_abs_self _)
    _ ≤ d + (Real.exp r - 1) * |d| := by
      rw [abs_mul]
      exact add_le_add (le_refl d) (mul_le_mul_of_nonneg_right hb (abs_nonneg d))

end SigmaModel.CompactFlow
