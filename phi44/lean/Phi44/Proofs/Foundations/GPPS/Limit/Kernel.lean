module

public import Phi44.Defs.S9.FiniteVolume
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # The finite-volume Gibbs kernel and DLR integrals -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Phi44.Proofs.GPPSLimit

private theorem glue_measurable_joint (U : Finset Site) :
    Measurable (fun z : Field × (U → ℝ) => glue U z.2 z.1) := by
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ U
  · simp only [glue, dite_eq_left hx]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [glue, dite_eq_right hx]
    exact (measurable_pi_apply _).comp measurable_fst

private theorem localEnergy_measurable (g m h : ℝ) (U : Finset Site) :
    Measurable (localEnergy g m h U) := by
  unfold localEnergy latticeGrad
  refine Finset.measurable_sum _ fun x _ => ?_
  have hgrad (y : Site) (k : Fin 4) :
      Measurable fun φ : Field => (φ (y + unitVec k) - φ y) ^ 2 / 2 := by fun_prop
  have hsum : Measurable (fun φ : Field => ∑ k,
      ((φ (x + unitVec k) - φ x) ^ 2 / 2 + if x - unitVec k ∈ U then 0
        else (φ (x - unitVec k + unitVec k) - φ (x - unitVec k)) ^ 2 / 2)) := by
    refine Finset.measurable_sum _ fun k _ => (hgrad x k).add ?_
    by_cases hk : x - unitVec k ∈ U
    · simpa only [ite_eq_left hk] using (measurable_const : Measurable fun _ : Field => (0 : ℝ))
    · simpa only [ite_eq_right hk] using hgrad (x - unitVec k) k
  exact ((hsum.add (by fun_prop)).add (by fun_prop)).sub (by fun_prop)

/-- The finite-volume specification depends measurably on the exterior. -/
public theorem specification_measurable (g m h : ℝ) (U : Finset Site) : Measurable (specification g m h U) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  let w (z : Field × (U → ℝ)) := boltzmannWeight g m h U z.1 z.2
  have hw : Measurable w := ENNReal.measurable_ofReal.comp <|
    Real.measurable_exp.comp ((localEnergy_measurable g m h U).comp (glue_measurable_joint U)).neg
  have hme : MeasurableSet ((fun z : Field × (U → ℝ) => glue U z.2 z.1) ⁻¹' A) :=
    (glue_measurable_joint U) hA
  have h (η : Field) : specification g m h U η A =
      ((∫⁻ z, w (η, z))⁻¹) * ∫⁻ z,
        ((fun z : Field × (U → ℝ) => glue U z.2 z.1) ⁻¹' A).indicator w (η, z) := by
    rw [specification, Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_glue U η) hA,
      withDensity_apply _ ((measurable_glue U η) hA), ← lintegral_indicator ((measurable_glue U η) hA)]
    rfl
  simp_rw [h]
  exact hw.lintegral_prod_right'.inv.mul ((hw.indicator hme).lintegral_prod_right')

/-- The probability kernel of the finite-volume specification. -/
@[expose] public noncomputable def gibbsKernel (g m h : ℝ) (U : Finset Site) :
    Kernel Field Field where
  toFun := specification g m h U
  measurable' := specification_measurable g m h U

/-- Evaluation of the finite-volume kernel. -/
public theorem gibbsKernel_apply (g m h : ℝ) (U : Finset Site) (η : Field) :
    gibbsKernel g m h U η = specification g m h U η := rfl

/-- DLR as an equality of measures, with the finite-volume kernel on the right. -/
public theorem dlr_comp {g m h : ℝ} {μ : Measure Field} (hμ : IsGibbs g m h μ) (U : Finset Site) :
    μ = gibbsKernel g m h U ∘ₘ μ := by
  ext A hA
  rw [Measure.bind_apply hA (gibbsKernel g m h U).aemeasurable]
  exact hμ.2 U A hA

/-- The DLR identity for integrable real observables. -/
public theorem dlr_integral {g m : ℝ} {μ : Measure Field} (hμ : IsGibbs g m 0 μ)
    (U : Finset Site) (hprob : ∀ η, IsProbabilityMeasure (specification g m 0 U η))
    {f : Field → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∫ η, ∫ x, f x ∂specification g m 0 U η ∂μ := by
  let K := gibbsKernel g m 0 U
  let : IsProbabilityMeasure μ := hμ.1
  let : IsMarkovKernel K := ⟨hprob⟩
  have he : (K ∘ₖ Kernel.const Unit μ) () = μ := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact (dlr_comp hμ U).symm
  have hi : Integrable f ((K ∘ₖ Kernel.const Unit μ) ()) := he.symm ▸ hf
  simpa only [he, Kernel.const_apply, gibbsKernel_apply, K] using Kernel.integral_comp hi

/-- The DLR identity for nonnegative measurable observables. -/
public theorem dlr_lintegral {g m : ℝ} {μ : Measure Field} (hμ : IsGibbs g m 0 μ)
    (U : Finset Site) {f : Field → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) = ∫⁻ η, ∫⁻ x, f x ∂specification g m 0 U η ∂μ := by
  conv_lhs => rw [dlr_comp hμ U]
  exact Measure.lintegral_bind (gibbsKernel g m 0 U).aemeasurable hf.aemeasurable

/-- Resampling the interior preserves every event determined by the exterior. -/
public theorem specification_lintegral_indicator (g lam h : ℝ) (U : Finset Site)
    (η : Field) {S : Set Field} (hS : MeasurableSet S)
    (he : ∀ z : U → ℝ, glue U z η ∈ S ↔ η ∈ S) {f : Field → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ φ, S.indicator f φ ∂specification g lam h U η) =
      S.indicator (fun ξ => ∫⁻ φ, f φ ∂specification g lam h U ξ) η := by
  classical
  by_cases hη : η ∈ S
  · rw [Set.indicator_of_mem hη]
    unfold specification
    simp only [lintegral_smul_measure]
    rw [lintegral_map (hf.indicator hS) (measurable_glue U η), lintegral_map hf (measurable_glue U η)]
    simp only [Set.indicator_of_mem ((he _).mpr hη)]
  · rw [Set.indicator_of_notMem hη]
    unfold specification
    rw [lintegral_smul_measure, lintegral_map (hf.indicator hS) (measurable_glue U η)]
    simp only [Set.indicator_of_notMem (fun hz => hη ((he _).mp hz)), lintegral_zero, smul_zero]

end Phi44.Proofs.GPPSLimit
