module

public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Integrability of bounded tests
Used in the entropy variational arguments at P2:L5355 and P2:L5569.
-/

public section

open MeasureTheory

namespace SigmaModel.EntropyKL

/-- A bounded measurable real function is integrable on a finite measure space. -/
theorem integrable_bounded {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} {M : ℝ}
    (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) : Integrable f μ :=
  (integrable_const M).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hM x)

/-- The exponential of a measurable function bounded above is integrable. -/
theorem integrable_exp_bounded {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} {M : ℝ}
    (hf : Measurable f) (hM : ∀ x, f x ≤ M) :
    Integrable (fun x => Real.exp (f x)) μ :=
  (integrable_const (Real.exp M)).mono' (Real.measurable_exp.comp hf).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (hM x))

end SigmaModel.EntropyKL
