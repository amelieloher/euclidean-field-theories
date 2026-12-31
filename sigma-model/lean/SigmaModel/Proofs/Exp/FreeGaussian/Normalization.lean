module

public import SigmaModel.Statements.Exp.Product
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Gaussian normalization (L1121–L1124, L1424–L1425, L1499). -/

public section

namespace SigmaModel.FreeGaussian

theorem normalization (n k : ℕ) (b c r ν first second : ℝ)
    (hb : 0 < b) (hc : 0 < c) (hr : 0 < r) :
    chartJ0 n ^ k *
      ((2 * Real.pi / b) ^ (((n : ℝ) - 1) * k / 2) *
        c ^ (((n : ℝ) - 1) / 2) * √r * Real.exp first) * Real.exp second =
      (gaussVol n b ^ k * Real.exp ν) *
        (Real.exp first *
          Real.exp (((n : ℝ) - 1) / 2 * Real.log c - ν + Real.log r / 2 + second)) := by
  have hp : 0 ≤ 2 * Real.pi / b := by positivity
  have hpow : (2 * Real.pi / b) ^ (((n : ℝ) - 1) * k / 2) =
      ((2 * Real.pi / b) ^ (((n : ℝ) - 1) / 2)) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp]
    congr 1
    ring
  rw [hpow, gaussVol, mul_pow, Real.rpow_def_of_pos hc, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos hr]
  simp only [Real.exp_add, Real.exp_sub]
  have hν : Real.exp ν ≠ 0 := (Real.exp_pos _).ne'
  field_simp

end SigmaModel.FreeGaussian
