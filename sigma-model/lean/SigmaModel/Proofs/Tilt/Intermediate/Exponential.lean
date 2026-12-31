module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The finite exponential sum for TiltIntermediate (P2:L5666)
Translation of the summation interval exposes the geometric tail.
-/

public section

namespace SigmaModel.TiltIntermediate

/-- The sum of a linear exponential over any finite set of depths above a given depth. -/
theorem sum_exp_depth_le {a H : ℝ} (ha : 0 < a) {i : ℕ} (S : Finset ℕ)
    (hS : ∀ d ∈ S, i ≤ d) :
    ∑ d ∈ S, Real.exp (-a*(H+d)) ≤
      (1 - Real.exp (-a))⁻¹ * Real.exp (-a*(H+i)) := by
  let f : ℕ → ℕ := fun d => d - i
  have hf : Set.InjOn f S := by
    intro x hx y hy hxy
    have h₁ := hS x hx
    have h₂ := hS y hy
    change x - i = y - i at hxy
    omega
  have he (d : ℕ) (hd : d ∈ S) :
      Real.exp (-a*(H+d)) = Real.exp (-a*(H+i)) * (Real.exp (-a))^(f d) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    dsimp [f]
    rw [Nat.cast_sub (hS d hd)]
    ring
  rw [Finset.sum_congr rfl he, ← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  classical
  rw [← Finset.sum_image hf]
  have hr := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le hr]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le hr).sum_le_tsum _
    (fun n _ => pow_nonneg (Real.exp_pos _).le n)

end SigmaModel.TiltIntermediate
