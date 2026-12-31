module

public import SigmaModel.Proofs.Entropy.Windows.MeasureDifference

/-!
# Bounded expectations in total variation (P2:L5721–5726)

The bound uses the positive part of the measure difference.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.TiltPathGain

/-- A bounded nonnegative test changes in mean by at most its bound times TV. -/
theorem lintegral_le_add_mul_tv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : X → ℝ≥0∞) (C : ℝ≥0∞) (hf : ∀ x, f x ≤ C) :
    (∫⁻ x, f x ∂μ) ≤ (∫⁻ x, f x ∂ν) + C * Bg.tv μ ν := by
  calc
    (∫⁻ x, f x ∂μ) ≤ ∫⁻ x, f x ∂(μ + (ν - μ)) :=
      lintegral_mono' (Measure.le_add_right le_rfl) le_rfl
    _ = (∫⁻ x, f x ∂ν) + ∫⁻ x, f x ∂(μ - ν) := by
      rw [EntropyWindows.measure_add_sub_balance, lintegral_add_measure]
    _ ≤ (∫⁻ x, f x ∂ν) + C * (μ - ν) Set.univ := by
      exact add_le_add_right ((lintegral_mono hf).trans_eq (lintegral_const C)) _
    _ ≤ _ := by gcongr; exact EntropyWindows.measure_sub_univ_le_tv μ ν

end SigmaModel.TiltPathGain
