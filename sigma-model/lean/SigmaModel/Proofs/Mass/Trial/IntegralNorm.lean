module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The probability-law norm comparison in MassAngleTrial, L6363–L6364. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MassTrial

/-- An L² bound on a function also bounds its mean norm under a probability law. -/
theorem integral_norm_le_of_eLpNorm_two {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → E}
    {b : ℝ} (hb : 0 ≤ b) (hf : AEStronglyMeasurable f μ)
    (h : eLpNorm f 2 μ ≤ ENNReal.ofReal b) : ∫ q, ‖f q‖ ∂μ ≤ b := by
  have h₁ : eLpNorm f 1 μ ≤ ENNReal.ofReal b :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans h
  rw [integral_norm_eq_lintegral_enorm hf, ← eLpNorm_one_eq_lintegral_enorm hf]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁).trans_eq (ENNReal.toReal_ofReal hb)

end SigmaModel.MassTrial
