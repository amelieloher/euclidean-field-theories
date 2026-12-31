module

import KPZ.Proofs.Sec06.Futures.Variation
public import KPZ.Defs.TrialOperators
public import Mathlib.Probability.Kernel.Defs
import KPZ.Proofs.Sec05.Trial.Signed
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! The signed-measure action of finite kernel differences. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.OneStep

variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]

public theorem signedIntegrable_bdd (ν : SignedMeasure A) {f : A → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : ν.Integrable f := by
  change Integrable f ν.variation
  rw [← SignedMeasure.totalVariation_eq_variation]
  exact Trial.integrable_bounded hf hB

private theorem signedIndicator (ν : SignedMeasure A) {S : Set A} (hS : MeasurableSet S) :
    integrateSigned ν (S.indicator (fun _ => 1)) = ν S := by
  let : IsFiniteMeasure ν.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  unfold integrateSigned
  rw [VectorMeasure.integral_indicator_const 1 hS]
  exact one_mul _

private theorem signedIntegral_sub (ν μ : SignedMeasure A) {f : A → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    integrateSigned (ν - μ) f = integrateSigned ν f - integrateSigned μ f :=
  VectorMeasure.integral_sub_vectorMeasure
    (signedIntegrable_bdd ν hf hB) (signedIntegrable_bdd μ hf hB)

public theorem signedIntegral_jordan (ν : SignedMeasure A) {f : A → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    integrateSigned ν f =
      (∫ x, f x ∂ν.toJordanDecomposition.posPart) -
        ∫ x, f x ∂ν.toJordanDecomposition.negPart := by
  conv_lhs => rw [← ν.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, signedIntegral_sub _ _ hf hB,
    Futures.integrateSigned_toMeasure, Futures.integrateSigned_toMeasure]

private theorem bounded_kernelIntegral (κ : Kernel A E) [IsFiniteKernel κ]
    {f : E → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) :
    ∀ x, |∫ y, f y ∂κ x| ≤ M * κ.bound.toReal := by
  intro x
  by_cases h : Nonempty E
  · have hM₀ := (abs_nonneg _).trans (hM (Classical.choice h))
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const
        (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hM y)).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono κ.bound_ne_top
        (κ.measure_le_bound x Set.univ)) hM₀)
  · let : IsEmpty E := not_nonempty_iff.mp h
    rw [Kernel.bound_eq_zero_of_isEmpty', ENNReal.toReal_zero, mul_zero,
      show κ x = 0 from Subsingleton.elim _ _, integral_zero_measure, abs_zero]

private noncomputable def kernelPushAux (κ : Kernel A E) [IsFiniteKernel κ]
    (ν : SignedMeasure A) : SignedMeasure E :=
  (κ ∘ₘ ν.toJordanDecomposition.posPart).toSignedMeasure -
    (κ ∘ₘ ν.toJordanDecomposition.negPart).toSignedMeasure

private theorem kernelPushAux_integral (κ : Kernel A E) [IsFiniteKernel κ]
    (ν : SignedMeasure A) {f : E → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    integrateSigned (kernelPushAux κ ν) f =
      integrateSigned ν (fun x => ∫ y, f y ∂κ x) := by
  have hmeas : Measurable (fun x => ∫ y, f y ∂κ x) :=
    hf.stronglyMeasurable.integral_kernel.measurable
  have hi (μ : Measure A) [IsFiniteMeasure μ] :
      (∫ y, f y ∂κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
    rw [Measure.comp_eq_comp_const_apply,
      Kernel.integral_comp (Trial.integrable_bounded hf hM), Kernel.const_apply]
  rw [kernelPushAux, signedIntegral_sub _ _ hf hM, Futures.integrateSigned_toMeasure,
    Futures.integrateSigned_toMeasure, hi, hi,
    signedIntegral_jordan _ hmeas (bounded_kernelIntegral κ hM)]

/-- The linear push of a finite signed input through a finite kernel. -/
public noncomputable def kernelPush (κ : Kernel A E) [IsFiniteKernel κ] :
    SignedMeasure A →ₗ[ℝ] SignedMeasure E where
  toFun := kernelPushAux κ
  map_add' ν μ := by
    ext S hS
    let f := S.indicator (fun _ => (1 : ℝ))
    have hf : Measurable f := measurable_const.indicator hS
    have hB (x : E) : |f x| ≤ 1 := by by_cases hx : x ∈ S <;> simp [f, hx]
    have hm : Measurable (fun x => ∫ y, f y ∂κ x) :=
      hf.stronglyMeasurable.integral_kernel.measurable
    have hb := bounded_kernelIntegral κ hB
    change kernelPushAux κ (ν + μ) S = (kernelPushAux κ ν + kernelPushAux κ μ) S
    rw [add_apply, ← signedIndicator (kernelPushAux κ (ν + μ)) hS,
      ← signedIndicator (kernelPushAux κ ν) hS, ← signedIndicator (kernelPushAux κ μ) hS]
    simp only [f] at hm hb
    rw [kernelPushAux_integral κ _ hf hB, kernelPushAux_integral κ _ hf hB,
      kernelPushAux_integral κ _ hf hB]
    exact VectorMeasure.integral_add_vectorMeasure
      (signedIntegrable_bdd ν hm hb) (signedIntegrable_bdd μ hm hb)
  map_smul' c ν := by
    ext S hS
    let f := S.indicator (fun _ => (1 : ℝ))
    have hf : Measurable f := measurable_const.indicator hS
    have hB (x : E) : |f x| ≤ 1 := by by_cases hx : x ∈ S <;> simp [f, hx]
    change kernelPushAux κ (c • ν) S = (c • kernelPushAux κ ν) S
    rw [smul_apply, ← signedIndicator (kernelPushAux κ (c • ν)) hS,
      ← signedIndicator (kernelPushAux κ ν) hS, kernelPushAux_integral κ _ hf hB,
      kernelPushAux_integral κ _ hf hB]
    exact VectorMeasure.integral_smul_vectorMeasure _ _

public theorem kernelPush_integral (κ : Kernel A E) [IsFiniteKernel κ]
    (ν : SignedMeasure A) {f : E → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    integrateSigned (kernelPush κ ν) f =
      integrateSigned ν (fun x => ∫ y, f y ∂κ x) :=
  kernelPushAux_integral κ ν hf hM

end KPZ.OneStep
