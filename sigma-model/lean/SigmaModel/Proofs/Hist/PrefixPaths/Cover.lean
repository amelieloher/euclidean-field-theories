module

public import Mathlib.MeasureTheory.Measure.AEMeasurable

/-! # Decomposition from finite measurable covers (P2:L1957–1963)

Deduplicate overlapping cover pieces by choosing the first containing piece.
This only requires measurability of the cover used to bound the marginal.
-/

public section

namespace SigmaModel.HistoryPrefixPaths

open MeasureTheory
open scoped ENNReal

/-- A finite measurable cover whose pushforwards are dominated gives a dominated decomposition. -/
theorem map_fin_cover {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {k : ℕ}
    (A : Fin k → Set α) (hA : ∀ i, MeasurableSet (A i))
    (hcover : ∀ᵐ x ∂μ, x ∈ ⋃ i, A i)
    {ν : Fin k → Measure β} (hν : ∀ i, (μ.restrict (A i)).map f ≤ ν i) :
    ∃ η : Fin k → Measure β, μ.map f = Measure.sum η ∧ ∀ i, η i ≤ ν i := by
  let B := disjointed A
  have hB (i : Fin k) : MeasurableSet (B i) := by
    change MeasurableSet (disjointed A i)
    rw [disjointed_apply]
    refine (hA i).diff ?_
    have hsup (S : Finset (Fin k)) : MeasurableSet (S.sup A) := by
      induction S using Finset.induction_on with
      | empty => exact MeasurableSet.empty
      | insert j S hj ih =>
        rw [Finset.sup_insert]
        exact (hA j).union ih
    exact hsup _
  have he : μ = Measure.sum fun i => μ.restrict (B i) := by
    rw [← Measure.restrict_iUnion (disjoint_disjointed A) hB, iUnion_disjointed]
    exact (Measure.restrict_eq_self_of_ae_mem hcover).symm
  refine ⟨fun i => (μ.restrict (B i)).map f, ?_, fun i => ?_⟩
  · conv_lhs => rw [he, Measure.map_sum hf.aemeasurable]
  · exact (Measure.map_mono (Measure.restrict_mono (disjointed_subset A i) le_rfl) hf).trans (hν i)

end SigmaModel.HistoryPrefixPaths
