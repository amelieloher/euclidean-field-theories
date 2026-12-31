module

public import KPZ.Defs.Measurements
import KPZ.Proofs.Sec10.MeasurementReduction.ObservationTimeLaw

/-! Probability and support of the scaled observation-time law. -/

open MeasureTheory Set

namespace KPZ

public theorem scaledObservationTimeLaw_probability (τ : ℝ) : IsProbabilityMeasure
  (scaledObservationTimeLaw τ) := by
  let : IsProbabilityMeasure observationTimeLaw := Foundations.observationTimeLawFacts.1
  exact ⟨by
    rw [scaledObservationTimeLaw, Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp⟩

public theorem scaledObservationTimeLaw_ae_mem {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ᵐ t ∂scaledObservationTimeLaw τ, t ∈ Icc 0 τ := by
  rw [scaledObservationTimeLaw]
  apply (ae_map_iff (p := fun t => t ∈ Icc 0 τ)
    (show AEMeasurable (fun t : ℝ => τ * t) observationTimeLaw from (by fun_prop))
    measurableSet_Icc).2
  have hs : ∀ᵐ t ∂observationTimeLaw, t ∈ Icc (0 : ℝ) 1 :=
    ae_iff.mpr Foundations.observationTimeLawFacts.2.1
  filter_upwards [hs] with t ht
  exact ⟨mul_nonneg hτ ht.1, mul_le_of_le_one_right hτ ht.2⟩

end KPZ
