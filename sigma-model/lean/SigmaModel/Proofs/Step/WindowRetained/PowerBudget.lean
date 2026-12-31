module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Elementary polynomial envelope arithmetic used for the tail jets
in LowWindowRetainedBound, L2030–L2034. -/

public section

namespace SigmaModel.WindowRetained

/-- Nonnegative product of two quantities bounded by powers of a common scale. -/
theorem power_budget_mul {T x y : ℝ} {i j : ℕ}
    (hT : 0 ≤ T) (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxi : x ≤ T ^ i) (hyj : y ≤ T ^ j) :
    x * y ≤ T ^ (i + j) := by
  rw [pow_add]
  exact mul_le_mul hxi hyj hy (pow_nonneg hT _)

/-- Addition increases a common power budget by at most one. -/
theorem power_budget_add {T x y : ℝ} {i j : ℕ}
    (hT : 2 ≤ T) (hx : x ≤ T ^ i) (hy : y ≤ T ^ j) :
    x + y ≤ T ^ (max i j + 1) := by
  have h₁ : x ≤ T ^ max i j := hx.trans (pow_le_pow_right₀ (by linarith) (le_max_left _ _))
  have h₂ : y ≤ T ^ max i j := hy.trans (pow_le_pow_right₀ (by linarith) (le_max_right _ _))
  rw [pow_succ]
  nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left hT
    (pow_nonneg (by linarith : 0 ≤ T) (max i j))]

/-- Taking a fixed natural power multiplies the exponent of a polynomial envelope. -/
theorem power_budget_pow {T x : ℝ} {i : ℕ} (hx : 0 ≤ x) (h : x ≤ T ^ i) (j : ℕ) :
    x ^ j ≤ T ^ (i * j) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ hx h j

end SigmaModel.WindowRetained
