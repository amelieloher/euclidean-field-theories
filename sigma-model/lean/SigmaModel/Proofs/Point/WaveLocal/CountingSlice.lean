module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! Square-integrable slices of counting-measure fields, L7407. -/

public section

open MeasureTheory

namespace SigmaModel

/-- Evaluating an L² field at a fixed counting-measure label gives an L² slice. -/
theorem countingSlice_memLp {X J E : Type*} [MeasurableSpace X] [MeasurableSpace J]
    [MeasurableSingletonClass J] [Countable J] [NormedAddCommGroup E]
    {μ : Measure X} [SFinite μ] (j : J) {v : X × J → E}
    (hv : MemLp v 2 (μ.prod Measure.count)) : MemLp (fun q => v (q, j)) 2 μ := by
  have hle : μ.prod (Measure.dirac j) ≤ μ.prod Measure.count := by
    apply Measure.prod_mono le_rfl
    have he := Measure.restrict_singleton (Measure.count : Measure J) j
    rw [Measure.count_singleton, one_smul] at he
    rw [← he]
    exact Measure.restrict_le_self
  have hp : MeasurePreserving (fun q => (q, j)) μ (μ.prod (Measure.dirac j)) :=
    ⟨measurable_id.prodMk measurable_const, (Measure.prod_dirac j).symm⟩
  exact (hv.mono_measure hle).comp_measurePreserving hp

end SigmaModel
