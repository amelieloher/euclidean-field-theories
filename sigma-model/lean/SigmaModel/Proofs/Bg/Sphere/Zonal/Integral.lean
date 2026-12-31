module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Differentiation over a compact parameter space for L3280. -/

public section

open MeasureTheory Set Filter Metric

namespace SigmaModel.Bg.Zonal

variable {X V β : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace β] [CompactSpace β] [MeasurableSpace β]
    {μ : Measure β} [IsFiniteMeasure μ]

omit [MeasurableSpace β] in
theorem exists_local_bound (B : X × β → ℝ) (hB : Continuous B) (x : X) :
    ∃ C : ℝ, ∀ y ∈ closedBall x 1, ∀ v : β, B (y, v) ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod isCompact_univ).bddAbove_image hB.continuousOn
  exact ⟨C, fun y hy v => hC ⟨(y, v), ⟨hy, mem_univ v⟩, rfl⟩⟩

theorem hasFDerivAt_compactIntegral {H : X → β → V} {D : X → β → X →L[ℝ] V}
    (hH : ∀ y, Integrable (H y) μ) (hD : ∀ y, AEStronglyMeasurable (D y) μ)
    (hd : ∀ y v, HasFDerivAt (H · v) (D y v) y)
    (B : X × β → ℝ) (hB : Continuous B) (hbound : ∀ y v, ‖D y v‖ ≤ B (y, v)) (x : X) :
    HasFDerivAt (fun y => ∫ v, H y v ∂μ) (∫ v, D x v ∂μ) x := by
  obtain ⟨C, hC⟩ := exists_local_bound B hB x
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (closedBall_mem_nhds x zero_lt_one) (Eventually.of_forall fun y => (hH y).aestronglyMeasurable)
    (hH x) (hD x) (ae_of_all _ fun v y hy => (hbound y v).trans (hC y hy v))
    (integrable_const C) (ae_of_all _ fun v y _ => hd y v)

end SigmaModel.Bg.Zonal
