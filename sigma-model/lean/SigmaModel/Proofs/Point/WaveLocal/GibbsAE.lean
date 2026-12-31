module

public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov

/-! Almost-everywhere restriction and resampling for Gibbs laws, L7407 and L7421. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

variable {n t w : ℕ} {β : ℝ} {μ : Measure (Config (Site t w) n)}

/-- A full-measure property restricts to almost every conditional fibre. -/
theorem gibbs_ae_resample (hn : 0 < n) (Q : Finset (Site t w))
    (hμ : μ.bind (Bg.condUpdate β Q) = μ) {P : Config (Site t w) n → Prop}
    (h : ∀ᵐ q ∂μ, P q) :
    ∀ᵐ η ∂μ, ∀ᵐ q ∂condLaw β Q η, P (glue Q q η) := by
  obtain ⟨K, _, hK⟩ := Bg.CondUpdateKernel.proof n t w hn β Q
  have he : K ∘ₘ μ = μ := by
    change μ.bind (fun η => K η) = μ
    simpa only [hK] using hμ
  filter_upwards [Measure.ae_ae_of_ae_comp (κ := K) (he.symm ▸ h)] with η hη
  rw [hK, Bg.condUpdate] at hη
  exact ae_of_ae_map (continuous_glue Q η).measurable.aemeasurable hη

/-- A measurable property which holds on almost every fibre holds globally. -/
theorem gibbs_ae_of_resample (hn : 0 < n) (Q : Finset (Site t w))
    (hμ : μ.bind (Bg.condUpdate β Q) = μ) {P : Config (Site t w) n → Prop}
    (hP : MeasurableSet {q | P q})
    (h : ∀ᵐ η ∂μ, ∀ᵐ q ∂condLaw β Q η, P (glue Q q η)) :
    ∀ᵐ q ∂μ, P q := by
  obtain ⟨K, _, hK⟩ := Bg.CondUpdateKernel.proof n t w hn β Q
  have he : K ∘ₘ μ = μ := by
    change μ.bind (fun η => K η) = μ
    simpa only [hK] using hμ
  rw [← he]
  apply Measure.ae_comp_of_ae_ae hP
  filter_upwards [h] with η hη
  rw [hK, Bg.condUpdate, ae_map_iff (continuous_glue Q η).measurable.aemeasurable hP]
  exact hη

/-- Every finite conditional Gibbs law has the same null sets as product area. -/
theorem condLaw_ae_eq_product (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) : ae (condLaw β Q η) = ae (productUnif Q n) := by
  let f : Config Q n → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (Real.exp (-energyOn β Q (glue Q q η)))
  let ν := (productUnif Q n).withDensity f
  have hprob := isProbabilityMeasure_condLaw hn β Q η
  have hmass : ν Set.univ ≠ ∞ := by
    intro h
    have he : condLaw β Q η Set.univ = 0 := by
      change (ν Set.univ)⁻¹ * ν Set.univ = 0
      simp [h]
    rw [hprob.measure_univ] at he
    exact one_ne_zero he
  have hν : ae ν = ae (productUnif Q n) := by
    apply le_antisymm (withDensity_absolutelyContinuous _ _).ae_le
    have hf : Measurable f := by
      unfold f
      exact (Real.continuous_exp.comp
        ((continuous_energyOn β Q).comp (continuous_glue Q η)).neg).measurable.ennreal_ofReal
    exact (withDensity_absolutelyContinuous' hf.aemeasurable
      (.of_forall fun q => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')).ae_le
  change ae ((ν Set.univ)⁻¹ • ν) = _
  rw [← hν]
  apply le_antisymm
  · exact Measure.ae_smul_measure_le _
  · intro P hP
    change ∀ᵐ q ∂(ν Set.univ)⁻¹ • ν, q ∈ P at hP
    change ∀ᵐ q ∂ν, q ∈ P
    rw [ae_iff, Measure.smul_apply, smul_eq_mul] at hP
    rw [ae_iff]
    exact (mul_eq_zero.mp hP).resolve_left (by simpa using hmass)

/-- The marginal on a finite region is absolutely continuous with respect to each conditional
law on that region. -/
theorem gibbs_restrict_ac (hn : 0 < n) (Q : Finset (Site t w))
    (hμ : μ.bind (Bg.condUpdate β Q) = μ) (ξ : Config (Site t w) n) :
    μ.map Q.restrict ≪ condLaw β Q ξ := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hzero
  rw [Measure.map_apply Q.measurable_restrict hs]
  have ha : ∀ᵐ q : Config (Site t w) n ∂μ, Q.restrict q ∉ s := by
    apply gibbs_ae_of_resample hn Q hμ (hs.preimage Q.measurable_restrict).compl
    apply Filter.Eventually.of_forall
    intro η
    have h : ∀ᵐ q ∂condLaw β Q ξ, q ∉ s := by
      rw [ae_iff]
      simpa using hzero
    rw [condLaw_ae_eq_product hn β Q ξ] at h
    rw [condLaw_ae_eq_product hn β Q η]
    filter_upwards [h] with q hq
    have he : Q.restrict (glue Q q η) = q := by
      funext x
      exact glue_of_mem q η x.property
    change Q.restrict (glue Q q η) ∉ s
    rw [he]
    exact hq
  rw [ae_iff] at ha
  simpa only [not_not, Set.preimage] using ha
/-- Freeze the complement of a finite region so that a full-measure property still holds
after replacing that complement in almost every input configuration. -/
theorem gibbs_ae_section [IsProbabilityMeasure μ] (hn : 0 < n) (Q : Finset (Site t w))
    (hμ : μ.bind (Bg.condUpdate β Q) = μ) {P : Config (Site t w) n → Prop}
    (h : ∀ᵐ q ∂μ, P q) :
    ∃ ξ : Config (Site t w) n, ∀ᵐ q ∂μ, P (glue Q (Q.restrict q) ξ) := by
  obtain ⟨ξ, hξ⟩ := (gibbs_ae_resample hn Q hμ h).exists
  have hm : Measurable (Q.restrict : Config (Site t w) n → Config Q n) :=
    Q.measurable_restrict
  refine ⟨ξ, ae_of_ae_map (μ := μ) (p := fun p : Config Q n => P (glue Q p ξ))
    hm.aemeasurable ?_⟩
  exact hξ.filter_mono (gibbs_restrict_ac hn Q hμ ξ).ae_le

end SigmaModel
