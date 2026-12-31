module

public import SigmaModel.Statements.Bg.Laws.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Two general facts on couplings

A coupling with a probability marginal is a probability measure, and it gives a
rectangle at most the geometric mean of the two marginal probabilities. They serve
`TiltFail` (P2:L5574–5578).
-/

public section

open MeasureTheory

namespace SigmaModel.Bg

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {T : Measure Ω} {P : Measure Ω'} {π : Measure (Ω × Ω')}

/-- A coupling whose first marginal is a probability measure is one. -/
theorem IsCoupling.isProbabilityMeasure [IsProbabilityMeasure T] (hπ : IsCoupling T P π) :
    IsProbabilityMeasure π := by
  have : IsProbabilityMeasure (π.map Prod.fst) := by
    rw [hπ.1]
    infer_instance
  exact Measure.isProbabilityMeasure_of_map (μ := π) (f := Prod.fst) measurable_fst.aemeasurable

/-- A coupling gives a rectangle at most the geometric mean of the marginals. -/
theorem IsCoupling.real_rectangle_le_sqrt [IsFiniteMeasure π] (hπ : IsCoupling T P π)
    {U : Set Ω} {V : Set Ω'} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    π.real {z | z.1 ∈ U ∧ z.2 ∈ V} ≤ Real.sqrt (T.real U) * Real.sqrt (P.real V) := by
  have : IsFiniteMeasure T := hπ.1 ▸ inferInstance
  have : IsFiniteMeasure P := hπ.2 ▸ inferInstance
  have h₁ : π.real {z | z.1 ∈ U ∧ z.2 ∈ V} ≤ T.real U := by
    rw [← hπ.1, map_measureReal_apply measurable_fst hU]
    exact measureReal_mono fun z hz => hz.1
  have h₂ : π.real {z | z.1 ∈ U ∧ z.2 ∈ V} ≤ P.real V := by
    rw [← hπ.2, map_measureReal_apply measurable_snd hV]
    exact measureReal_mono fun z hz => hz.2
  rw [← Real.sqrt_mul measureReal_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]
  exact mul_le_mul h₁ h₂ measureReal_nonneg measureReal_nonneg

end SigmaModel.Bg
