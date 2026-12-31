module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Weak convergence of moments of continuous bounded tests, L6629. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace SigmaModel.MassPlaneWitness

theorem covariance_tendsto {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι}
    {ν : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : Tendsto ν l (𝓝 μ)) {F G : X → ℝ} (hF : Continuous F) (hG : Continuous G) :
    Tendsto (fun i => covariance F G (ν i).1) l (𝓝 (covariance F G μ.1)) := by
  have hi (f : X → ℝ) (hf : Continuous f) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
      (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)
  have hm (v : ProbabilityMeasure X) :
      covariance F G v.1 = (∫ x, F x * G x ∂v.1) -
        (∫ x, F x ∂v.1) * (∫ x, G x ∂v.1) := by
    let : IsProbabilityMeasure v.1 := v.2
    rw [covariance_eq_sub
      (hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hG.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    rfl
  simp only [hm]
  exact (hi _ (hF.mul hG)).sub ((hi _ hF).mul (hi _ hG))

theorem variance_tendsto {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι}
    {ν : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : Tendsto ν l (𝓝 μ)) {F : X → ℝ} (hF : Continuous F) :
    Tendsto (fun i => variance F (ν i).1) l (𝓝 (variance F μ.1)) := by
  simpa only [covariance_self hF.measurable.aemeasurable] using covariance_tendsto h hF hF

end SigmaModel.MassPlaneWitness
