module

public import SigmaModel.Proofs.Bg.Gauss.Jets.Exponential
public import SigmaModel.Proofs.Bg.Gauss.Charts.LocalBounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi

/-! Gaussian domination for `DensityTransferSmooth` (L1509–L1514). -/

public section

namespace SigmaModel.TransferSmooth

open MeasureTheory

/-- A polynomial in the sum of coordinate squares can be absorbed by widening the Gaussian. -/
theorem polynomial_gaussian_bound {r : ℕ} {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ r * Real.exp (-a * t) ≤ C * Real.exp (-(a / 2) * t) := by
  let b := a / 2
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨(r.factorial : ℝ) / b ^ r * Real.exp b, by positivity, ?_⟩
  intro t ht
  have hbt : 0 ≤ b * (1 + t) := by positivity
  have hexp := Real.pow_div_factorial_le_exp (b * (1 + t)) hbt r
  have hp : (1 + t) ^ r ≤ (r.factorial : ℝ) / b ^ r * Real.exp (b * (1 + t)) := by
    rw [mul_pow] at hexp
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb _)]
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : (0 : ℝ) < r.factorial)).mp hexp
  calc
    _ ≤ ((r.factorial : ℝ) / b ^ r * Real.exp (b * (1 + t))) * Real.exp (-a * t) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [b]
      ring

end SigmaModel.TransferSmooth
