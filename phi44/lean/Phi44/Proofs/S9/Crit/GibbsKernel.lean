module

public import Phi44.Statements.Foundations.S9.Correlation
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The finite-volume Gibbs specification as a measurable kernel.
This lets the DLR equality be applied to integrable observables. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Phi44.Proofs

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
public theorem critical_specification_measurable (g m h : ℝ) (U : Finset Site) : Measurable (specification g m h U) := by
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
@[expose] public noncomputable def criticalGibbsKernel (g m h : ℝ) (U : Finset Site) :
    Kernel Field Field where
  toFun := specification g m h U
  measurable' := critical_specification_measurable g m h U

/-- Evaluation of the finite-volume kernel. -/
public theorem criticalGibbsKernel_apply (g m h : ℝ) (U : Finset Site) (η : Field) :
    criticalGibbsKernel g m h U η = specification g m h U η := rfl

/-- DLR as an equality of measures, with the finite-volume kernel on the right. -/
public theorem critical_DLR_comp {g m h : ℝ} {μ : Measure Field} (hμ : IsGibbs g m h μ) (U : Finset Site) :
    μ = criticalGibbsKernel g m h U ∘ₘ μ := by
  ext A hA
  rw [Measure.bind_apply hA (criticalGibbsKernel g m h U).aemeasurable]
  exact hμ.2 U A hA

/-- The conditional expectation of an integrable observable multiplied by
a function of the exterior is the exterior value times its conditional mean. -/
public theorem critical_specification_mul_exterior (g m h : ℝ) (U : Finset Site)
    (η : Field) {F G : Field → ℝ} (hF : Measurable F) (hG : Measurable G)
    (he : ∀ z : U → ℝ, G (glue U z η) = G η) :
    (∫ φ, F φ * G φ ∂specification g m h U η) =
      (∫ φ, F φ ∂specification g m h U η) * G η := by
  unfold specification
  rw [integral_smul_measure, integral_smul_measure, integral_map (measurable_glue U η).aemeasurable
    (show Measurable (fun φ => F φ * G φ) from hF.mul hG).aestronglyMeasurable, integral_map (measurable_glue U η).aemeasurable hF.aestronglyMeasurable]
  simp_rw [he, integral_mul_const, smul_eq_mul]
  ring

end Phi44.Proofs
