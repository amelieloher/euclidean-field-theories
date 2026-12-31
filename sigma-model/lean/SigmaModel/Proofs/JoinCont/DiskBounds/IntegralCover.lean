module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integral bound for a finite cover, used in C1–C2, P2:L4158–4219. -/

public section

open MeasureTheory Set

namespace SigmaModel.JoinContDiskBound

/-- The integral of a nonnegative function over a covered set is at most the sum
of its integrals over the covering sets. Integrability is local to the cover. -/
theorem setIntegral_le_sum_of_subset_biUnion {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} {S : Set X} {U : ι → Set X} {T : Finset ι}
    (hS : S ⊆ ⋃ i ∈ T, U i)
    (hneg : ∀ i ∈ T, 0 ≤ᵐ[μ.restrict (U i)] f)
    (hint : ∀ i ∈ T, IntegrableOn f (U i) μ) :
    (∫ x in S, f x ∂μ) ≤ ∑ i ∈ T, ∫ x in U i, f x ∂μ := by
  have hμ : μ.restrict S ≤ ∑ i ∈ T, μ.restrict (U i) := by
    refine (Measure.restrict_mono hS le_rfl).trans ?_
    rw [← Measure.sum_coe_finset]
    exact Measure.restrict_biUnion_le T.countable_toSet
  rw [← integral_finsetSum_measure hint]
  exact integral_mono_measure hμ (ae_finsetSum_measure_iff.mpr hneg)
    (integrable_finsetSum_measure.mpr hint)

end SigmaModel.JoinContDiskBound
