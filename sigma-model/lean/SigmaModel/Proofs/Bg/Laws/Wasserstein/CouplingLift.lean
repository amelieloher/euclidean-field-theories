module

public import SigmaModel.Statements.Bg.Laws.Wasserstein
public import Mathlib.Probability.Kernel.Composition.ParallelComp

/-!
# Lifting a coupling through measurable profiles

Proves `CouplingLift.Stmt` for the measured profiles at L8171, L8268 and L8299.
For each measurable rectangle, the conditional kernels recover its indicator almost surely
under the profile coupling.



-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.Bg

private theorem condDistrib_preimage {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [StandardBorelSpace X] [Nonempty X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → A} (hf : Measurable f) {S : Set A} (hS : MeasurableSet S) :
    ∀ᵐ a ∂μ.map f, condDistrib id f μ a (f ⁻¹' S) = S.indicator 1 a := by
  have joint : (μ.map f) ⊗ₘ condDistrib id f μ = μ.map fun x => (f x, x) :=
    compProd_map_condDistrib hf.aemeasurable aemeasurable_id
  have hx : Measurable fun x => (f x, x) := hf.prodMk measurable_id
  have outside (T : Set A) (hT : MeasurableSet T) :
      ∀ᵐ a ∂μ.map f, a ∉ T → condDistrib id f μ a (f ⁻¹' T) = 0 := by
    have hzero : ((μ.map f) ⊗ₘ condDistrib id f μ) (Tᶜ ×ˢ (f ⁻¹' T)) = 0 := by
      rw [joint, Measure.map_apply hx (hT.compl.prod (hf hT))]
      convert measure_empty (μ := μ) using 2
      ext x
      simp
    rw [Measure.compProd_apply_prod hT.compl (hf hT),
      setLIntegral_eq_zero_iff hT.compl (Kernel.measurable_coe _ (hf hT))] at hzero
    filter_upwards [hzero] with a ha haT using ha haT
  filter_upwards [outside S hS, outside Sᶜ hS.compl] with a h₁ h₂
  by_cases ha : a ∈ S
  · have h := h₂ (by simpa using ha)
    rw [Set.preimage_compl, prob_compl_eq_zero_iff (hf hS)] at h
    simp [ha, h]
  · simp [ha, h₁ ha]

private theorem bind_condDistrib_id {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [StandardBorelSpace X] [Nonempty X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → A} (hf : Measurable f) :
    (μ.map f).bind (condDistrib id f μ) = μ := by
  simpa using condDistrib_comp_map (μ := μ) (X := f) (Y := id)
    hf.aemeasurable aemeasurable_id

theorem CouplingLift.proof : CouplingLift.Stmt := by
  intro X Y A B _ _ _ _ _ _ μ ν _ _ f g hf hg π hπ
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  have : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    have h := congrArg (fun m : Measure A => m Set.univ) hπ.1
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ,
      Measure.map_apply hf MeasurableSet.univ] using h
  let κ := condDistrib id f μ
  let η := condDistrib id g ν
  refine ⟨π.bind (κ ∥ₖ η), ⟨?_, ?_⟩, ?_⟩
  · conv_rhs => rw [← bind_condDistrib_id μ hf, ← hπ.1]
    ext s hs
    rw [Measure.map_apply measurable_fst hs,
      Measure.bind_apply (measurable_fst hs) (Kernel.aemeasurable _),
      Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hs) measurable_fst]
    refine lintegral_congr fun p => ?_
    rw [← Set.prod_univ, Kernel.parallelComp_apply_prod]
    simp [κ]
  · conv_rhs => rw [← bind_condDistrib_id ν hg, ← hπ.2]
    ext s hs
    rw [Measure.map_apply measurable_snd hs,
      Measure.bind_apply (measurable_snd hs) (Kernel.aemeasurable _),
      Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hs) measurable_snd]
    refine lintegral_congr fun p => ?_
    rw [← Set.univ_prod, Kernel.parallelComp_apply_prod]
    simp [η]
  · refine Measure.ext_prod_iff.mpr fun {S T} hS hT => ?_
    have hfg : Measurable (Prod.map f g) := hf.prodMap hg
    rw [Measure.map_apply hfg (hS.prod hT),
      Measure.bind_apply (hfg (hS.prod hT)) (Kernel.aemeasurable _)]
    have hκ : ∀ᵐ p ∂π, κ p.1 (f ⁻¹' S) = S.indicator 1 p.1 := by
      have h := condDistrib_preimage μ hf hS
      rw [← hπ.1] at h
      exact ae_of_ae_map measurable_fst.aemeasurable h
    have hη : ∀ᵐ p ∂π, η p.2 (g ⁻¹' T) = T.indicator 1 p.2 := by
      have h := condDistrib_preimage ν hg hT
      rw [← hπ.2] at h
      exact ae_of_ae_map measurable_snd.aemeasurable h
    calc
      ∫⁻ p, (κ ∥ₖ η) p (Prod.map f g ⁻¹' S ×ˢ T) ∂π
          = ∫⁻ p, (S ×ˢ T).indicator 1 p ∂π := by
        refine lintegral_congr_ae ?_
        filter_upwards [hκ, hη] with p hp hq
        change (κ ∥ₖ η) p ((f ⁻¹' S) ×ˢ (g ⁻¹' T)) = _
        rw [Kernel.parallelComp_apply_prod, hp, hq]
        by_cases ha : p.1 ∈ S <;> by_cases hb : p.2 ∈ T <;> simp [Set.indicator, ha, hb]
      _ = π (S ×ˢ T) := lintegral_indicator_one (hS.prod hT)

end SigmaModel.Bg
