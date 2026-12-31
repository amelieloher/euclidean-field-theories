module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Coordinate integrals on finite products

Auxiliary factorization for EntropyConditionalProduct, P2:L5346–5351.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.EntropyProduct

/-- The integral of a product of one-coordinate nonnegative functions factors on
a finite dependent product of probability measures. -/
theorem lintegral_pi_coordinates {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (ν i)]
    (f : ∀ i, X i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi ν) = ∏ i, ∫⁻ z, f i z ∂ν i := by
  classical
  calc
    _ = ∏ i, ∫⁻ x, f i (x i) ∂Measure.pi ν :=
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
        (fun i (x : ∀ j, X j) => f i (x i))
        (iIndepFun_pi (μ := ν) (fun i => (hf i).aemeasurable))
        (fun i => (hf i).comp (measurable_pi_apply i))
    _ = _ := ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← lintegral_map (hf i) (measurable_pi_apply i), Measure.pi_map_eval]
  simp

end SigmaModel.EntropyProduct
