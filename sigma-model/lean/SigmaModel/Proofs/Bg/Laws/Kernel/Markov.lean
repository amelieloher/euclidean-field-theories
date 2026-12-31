module

public import SigmaModel.Statements.Bg.Laws.CondTower

/-!
# Conditional resampling kernels

`CondLawKernel` and `CondUpdateKernel` for the conditional Gibbs density of
L203–L209 and L239–L241.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.Bg

/-- Gluing the interior and full configurations is jointly continuous. -/
theorem LawKernel.continuous_glue_joint {n t w : ℕ} (Q : Finset (Site t w)) :
    Continuous (fun p : Config (Site t w) n × Config Q n => glue Q p.2 p.1) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ Q
  · simp only [glue, hx, dite_true]
    exact (continuous_apply (⟨x, hx⟩ : Q)).comp continuous_snd
  · simp only [glue, hx, dite_false]
    exact (continuous_apply x).comp continuous_fst

/-- The unnormalised Gibbs weight is jointly continuous in the boundary and interior spins. -/
theorem LawKernel.continuous_weight {n t w : ℕ} (β : ℝ) (Q : Finset (Site t w)) :
    Continuous (fun p : Config (Site t w) n × Config Q n =>
      Real.exp (-energyOn β Q (glue Q p.2 p.1))) :=
  Real.continuous_exp.comp (((continuous_energyOn β Q).comp (continuous_glue_joint Q)).neg)

private theorem measurable_condLaw {n t w : ℕ} (hn : 0 < n) (β : ℝ)
    (Q : Finset (Site t w)) : Measurable (condLaw β Q : Config (Site t w) n → _) := by
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif Q n) := by unfold productUnif; infer_instance
  let ν (η : Config (Site t w) n) := (productUnif Q n).withDensity fun q =>
    ENNReal.ofReal (Real.exp (-energyOn β Q (glue Q q η)))
  have hν : Measurable ν :=
    measurable_withDensity (LawKernel.continuous_weight β Q).measurable.ennreal_ofReal
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable fun η => normalize (ν η) s
  simp only [normalize, Measure.smul_apply, smul_eq_mul]
  exact ((Measure.measurable_coe MeasurableSet.univ).comp hν).inv.mul
    ((Measure.measurable_coe hs).comp hν)

theorem CondLawKernel.proof : CondLawKernel.Stmt := by
  intro n t w hn β Q
  have := isProbabilityMeasure_sphUnif hn
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphUnif n)
  let extend (ξ : Config {x : Site t w // x ∉ Q} n) (x : Site t w) : Sph n :=
    if hx : x ∉ Q then ξ ⟨x, hx⟩ else s
  have hExtend : Measurable extend := by
    refine Measurable.of_eval fun x => ?_
    by_cases hx : x ∉ Q
    · simp only [extend, dite_eq_left hx]
      exact measurable_pi_apply (⟨x, hx⟩ : {x // x ∉ Q})
    · simp only [extend, dite_eq_right hx]
      exact measurable_const
  let κ : Kernel (Config {x : Site t w // x ∉ Q} n) (Config Q n) :=
    ⟨condLaw β Q ∘ extend, (measurable_condLaw hn β Q).comp hExtend⟩
  refine ⟨κ, ⟨fun ξ => isProbabilityMeasure_condLaw hn β Q (extend ξ)⟩, fun η => ?_⟩
  have hGlue (q : Config Q n) : glue Q q (extend (exterior Q η)) = glue Q q η := by
    funext x
    by_cases hx : x ∈ Q <;> simp [glue, extend, exterior, hx]
  change condLaw β Q (extend (exterior Q η)) = condLaw β Q η
  simp only [condLaw, hGlue]

private theorem measurable_condUpdate {n t w : ℕ} (hn : 0 < n) (β : ℝ)
    (Q : Finset (Site t w)) : Measurable (condUpdate β Q : Config (Site t w) n → _) := by
  let κ : Kernel (Config (Site t w) n) (Config Q n) :=
    ⟨condLaw β Q, measurable_condLaw hn β Q⟩
  have : IsMarkovKernel κ := ⟨isProbabilityMeasure_condLaw hn β Q⟩
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let A := (fun p : Config (Site t w) n × Config Q n => glue Q p.2 p.1) ⁻¹' s
  have hA : MeasurableSet A := (LawKernel.continuous_glue_joint Q).measurable hs
  have hEval (η : Config (Site t w) n) : condUpdate β Q η s = κ η (Prod.mk η ⁻¹' A) :=
    Measure.map_apply (continuous_glue Q η).measurable hs
  simp only [hEval]
  exact Kernel.measurable_kernel_prodMk_left hA

theorem CondUpdateKernel.proof : CondUpdateKernel.Stmt := by
  intro n t w hn β Q
  let κ : Kernel (Config (Site t w) n) (Config (Site t w) n) :=
    ⟨condUpdate β Q, measurable_condUpdate hn β Q⟩
  refine ⟨κ, ⟨fun η => ?_⟩, fun _ => rfl⟩
  have := isProbabilityMeasure_condLaw hn β Q η
  change IsProbabilityMeasure ((condLaw β Q η).map (fun q => glue Q q η))
  infer_instance

end SigmaModel.Bg
