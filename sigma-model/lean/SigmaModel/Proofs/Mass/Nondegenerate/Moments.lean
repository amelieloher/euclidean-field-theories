module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory

/-! Moment conversion and Cauchy–Schwarz used for L6354–L6359. -/

public section

namespace SigmaModel.MassNondegenerate

open MeasureTheory
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
    [SecondCountableTopologyEither Ω E]
    {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Convert an integral power bound from an extended Lp norm for continuous functions. -/
theorem integral_pow_norm_le {f : Ω → E} (hf : Continuous f) {m : ℕ}
    (hm : 0 < m) {C : ℝ} (hC : 0 ≤ C)
    (h : eLpNorm f (m : ℝ≥0∞) μ ≤ ENNReal.ofReal C) :
    (∫ q, ‖f q‖ ^ m ∂μ) ≤ C ^ m := by
  have hp : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp (ENNReal.natCast_ne_top m)
    hf.aestronglyMeasurable, ENNReal.toReal_natCast] at h
  have hh := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ m by positivity)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by exact_mod_cast hm.ne'),
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hC (by positivity),
    Real.rpow_natCast] at hh
  have hi : Integrable (fun q => ‖f q‖ ^ m) μ :=
    (hf.norm.pow m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫⁻ q, ‖f q‖ₑ ^ (m : ℝ) ∂μ) =
      ENNReal.ofReal (∫ q, ‖f q‖ ^ m ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun q => by positivity)]
    congr 1
    funext q
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _)]
    simp [enorm, ENNReal.ofReal]
  rw [he] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hC m)).mp hh

end SigmaModel.MassNondegenerate
