module

public import SigmaModel.Defs.Spins
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Real density integrals for ProbNormalizedScore
P2:L3141–3145, L3529–3534.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ProbScore

/-- Integrating against a normalized nonnegative real density gives a quotient. -/
theorem integral_normalize_real_density {X : Type*} [MeasurableSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure X) {w : X → ℝ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) (f : X → E) :
    (∫ x, f x ∂normalize (ν.withDensity fun x => ENNReal.ofReal (w x))) =
      (∫ x, w x ∂ν)⁻¹ • ∫ x, w x • f x ∂ν := by
  rw [normalize, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (ae_of_all ν fun _ => ENNReal.ofReal_lt_top)]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ENNReal.toReal_inv,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all ν hn) hw.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal (hn _)]

/-- An integrable weighted test is integrable for the normalized density. -/
theorem integrable_normalize_real_density {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {w f : X → ℝ} (hw : Measurable w) (hn : ∀ x, 0 ≤ w x)
    (hf : Integrable (fun x => f x * w x) ν) :
    Integrable f (normalize (ν.withDensity fun x => ENNReal.ofReal (w x))) := by
  apply Integrable.to_average
  apply (integrable_withDensity_iff hw.ennreal_ofReal
    (ae_of_all ν fun _ => ENNReal.ofReal_lt_top)).2
  simpa only [ENNReal.toReal_ofReal (hn _)] using hf

end SigmaModel.ProbScore
