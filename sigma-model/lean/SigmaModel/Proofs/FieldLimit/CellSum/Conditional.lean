module

public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Proofs.Bg.Laws.Tower.Fubini

/-! Conditional averaging on nested Gibbs regions, used at L8029–L8033. -/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.FieldCellSum

open Bg

noncomputable section

variable {n t w : ℕ}

local notation "Ω" => Config (Site t w) n

/-- Conditional average of a real measurable test under the Gibbs update. -/
@[expose] def average (β : ℝ) (Q : Finset (Site t w)) (f : Ω → ℝ) (η : Ω) : ℝ :=
  ∫ q, f (glue Q q η) ∂condLaw β Q η

theorem average_measurable (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (f : Ω → ℝ) (hf : Measurable f) : Measurable (average β Q f) := by
  obtain ⟨κ, _, hk⟩ := CondUpdateKernel.proof n t w hn β Q
  have he (η : Ω) : average β Q f η = ∫ q, f q ∂κ η := by
    rw [hk, condUpdate, integral_map (continuous_glue Q η).measurable.aemeasurable
      hf.aestronglyMeasurable]
    rfl
  rw [funext he]
  exact (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable

/-- Averaging over an inner region before the outer region leaves the outer
conditional average unchanged, for integrable tests under an invariant law. -/
theorem average_tower_ae (hn : 0 < n) (β : ℝ) {Z Q : Finset (Site t w)}
    (hZ : Z ⊆ Q) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β Q) = μ)
    (f : Ω → ℝ) (hf : Measurable f) (hi : Integrable f μ) :
    average β Q (average β Z f) =ᵐ[μ] average β Q f := by
  have h := (CondLawFubini.proof n t w hn β μ Q hμ ℝ f hi).1
  filter_upwards [h] with η hη
  let ν := condUpdate β Q η
  have : IsProbabilityMeasure ν := by
    let := isProbabilityMeasure_condLaw hn β Q η
    unfold ν condUpdate
    infer_instance
  have hν : ν.bind (condUpdate β Z) = ν := (CondTower.proof n t w hn β Z Q hZ η).1
  have hfν : Integrable f ν := by
    apply (integrable_map_measure hf.aestronglyMeasurable
      (continuous_glue Q η).measurable.aemeasurable).mpr
    exact hη
  have he := (CondLawFubini.proof n t w hn β ν Z hν ℝ f hfν).2.2
  change (∫ q, average β Z f q ∂ν) = ∫ q, f q ∂ν at he
  rw [show ν = (condLaw β Q η).map (fun q => glue Q q η) from rfl,
    integral_map (continuous_glue Q η).measurable.aemeasurable
      (average_measurable hn β Z f hf).aestronglyMeasurable,
    integral_map (continuous_glue Q η).measurable.aemeasurable hf.aestronglyMeasurable] at he
  exact he

end

end SigmaModel.FieldCellSum
