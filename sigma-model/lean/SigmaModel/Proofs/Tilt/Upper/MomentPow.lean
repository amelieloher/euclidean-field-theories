module

public import SigmaModel.Defs.Euclid.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# A moment of natural order from an `Lᵏ` bound

A general fact, used for `TiltUpper` to read the moment bounds of p.cal.scalar (P2:L5251).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.TiltUpper

/-- An `Lᵏ` bound for a natural exponent bounds the `k`-th moment of the norm. -/
theorem integral_norm_pow_le {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} {f : Ω → F} {k : ℕ} (hk : k ≠ 0) {c : ℝ}
    (hf : MemLp f ((k : ℝ≥0) : ℝ≥0∞) μ) (hc : euclidLp μ (k : ℝ≥0) f ≤ c) :
    ∫ ω, ‖f ω‖ ^ k ∂μ ≤ c ^ k := by
  have hk0 : ((k : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
  have hI : 0 ≤ ∫ ω, ‖f ω‖ ^ k ∂μ := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  have he : euclidLp μ (k : ℝ≥0) f = (∫ ω, ‖f ω‖ ^ k ∂μ) ^ (k : ℝ)⁻¹ := by
    unfold euclidLp
    rw [hf.eLpNorm_eq_integral_rpow_norm hk0 ENNReal.coe_ne_top]
    simp only [ENNReal.coe_toReal, NNReal.coe_natCast, Real.rpow_natCast]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg hI _)
  rw [he] at hc
  calc ∫ ω, ‖f ω‖ ^ k ∂μ = ((∫ ω, ‖f ω‖ ^ k ∂μ) ^ (k : ℝ)⁻¹) ^ k :=
        (Real.rpow_inv_natCast_pow hI hk).symm
    _ ≤ c ^ k := pow_le_pow_left₀ (Real.rpow_nonneg hI _) hc k

end SigmaModel.TiltUpper
