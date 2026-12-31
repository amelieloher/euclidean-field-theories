module

public import YMFlow.Defs.Correlation

/-!
# Infinite-volume limits: convergence of the expectations of local observables

An infinite-volume limit (`IsInfiniteVolumeLimit`, `Defs/Correlation.lean`) is a weak limit of the images
of Wilson's laws under the periodic extension. Proved here: along its sequence of sides, the
expectation of every continuous function of finitely many links converges to its expectation under the
limit (the working note for M1, Statement 1.3; this is what the proofs use, sections/05-proofs.tex:121).
-/

public section

noncomputable section

namespace YMFlow

open MeasureTheory Filter Topology

variable {N : ℕ}

/-- Along the sequence of sides of an infinite-volume limit, the expectation under Wilson's law of
every continuous function of finitely many links of the periodic extension converges to its
expectation under the limit. (Every continuous function of the field is bounded, the space of fields
being compact; the finite support is not used.) -/
theorem IsInfiniteVolumeLimit.tendsto_integral {β : ℝ} {L₂ : ℕ+}
    {μ : ProbabilityMeasure (Field ℤ (SU N))} (h : IsInfiniteVolumeLimit N β L₂ μ) :
    ∃ L : ℕ → ℕ+, (∀ k, (L₂ : ℕ) ∣ (L k : ℕ)) ∧ Tendsto (fun k => (L k : ℕ)) atTop atTop ∧
      ∀ Ψ : Field ℤ (SU N) → ℝ, IsLocalObservable Ψ →
        Tendsto (fun k => ∫ U, Ψ (periodic (L k) U) ∂wilsonLaw (L k) β) atTop
          (𝓝 (∫ U, Ψ U ∂(μ : Measure (Field ℤ (SU N))))) := by
  obtain ⟨L, hdiv, hL, hconv⟩ := h
  refine ⟨L, hdiv, hL, fun Ψ hΨ => ?_⟩
  let f : BoundedContinuousFunction (Field ℤ (SU N)) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨Ψ, hΨ.1⟩
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv f
  have h2 : ∀ k, ∫ U, f U ∂((periodicWilson N β (L k) : ProbabilityMeasure _) :
      Measure (Field ℤ (SU N))) = ∫ U, Ψ (periodic (L k) U) ∂wilsonLaw (L k) β := fun k =>
    integral_map (measurable_periodic (L k)).aemeasurable hΨ.1.aestronglyMeasurable
  simp only [h2] at h1
  exact h1

end YMFlow
