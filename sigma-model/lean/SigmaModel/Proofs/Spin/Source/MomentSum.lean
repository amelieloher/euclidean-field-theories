module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Summing the higher harmonic moments
L3483–L3489 and L3500. A finite sum of coefficient moments with
their noise powers is bounded by the lowest noise power and the
highest prescribed size power.
-/

public section

namespace SigmaModel.SpinSource

open MeasureTheory

/-- Adding a higher-order remainder to a polynomial sum only adds its
absolute first moment to the estimate. -/
theorem integral_norm_add_bound {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) (f r : X → E) (hf : Integrable f μ) (hr : Integrable r μ)
    {B R : ℝ} (hB : ∫ z, ‖f z‖ ∂μ ≤ B) (hR : ∫ z, ‖r z‖ ∂μ ≤ R) :
    (∫ z, ‖f z + r z‖ ∂μ) ≤ B + R := by
  calc
    _ ≤ ∫ z, ‖f z‖ + ‖r z‖ ∂μ :=
      integral_mono (hf.add hr).norm (hf.norm.add hr.norm) fun z => norm_add_le _ _
    _ = _ + _ := integral_add hf.norm hr.norm
    _ ≤ _ := add_le_add hB hR

end SigmaModel.SpinSource
