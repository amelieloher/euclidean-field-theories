module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.Floor.Semiring

/-! Polynomially weighted geometric series for the scale sums at L4915 and L4945. -/

public section

namespace SigmaModel.CostBudget

theorem summable_geometric_affine_rpow {ρ c a : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hc : 0 ≤ c) (ha : 0 ≤ a) :
    Summable (fun j : ℕ => ρ ^ j * (1 + c * ((j : ℝ) + 1)) ^ a) := by
  let m := ⌈a⌉₊
  have h := summable_pow_mul_geometric_of_norm_lt_one m
    (r := ρ) (by rwa [Real.norm_eq_abs, abs_of_pos hρ])
  have hs := (summable_nat_add_iff 1).2 h
  have ht := hs.mul_left ((1 + c) ^ a / ρ)
  refine ht.of_nonneg_of_le (fun j => by positivity) fun j => ?_
  have hj : 1 ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hb : 1 + c * ((j : ℝ) + 1) ≤ (1 + c) * ((j : ℝ) + 1) := by linarith
  calc
    _ ≤ ρ ^ j * ((1 + c) * ((j : ℝ) + 1)) ^ a := by
      gcongr
    _ ≤ ρ ^ j * ((1 + c) ^ a * ((j : ℝ) + 1) ^ m) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      gcongr
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hj (Nat.le_ceil a)
    _ = _ := by
      push_cast
      rw [pow_succ]
      field_simp

end SigmaModel.CostBudget
