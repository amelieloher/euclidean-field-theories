module

public import Phi44Eps.Defs.S1112.SignedMeasures
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals against signed measures

The integral against a signed measure is the difference of those against the two parts of its Jordan decomposition. An integral over a parameter may be taken out
(`enorm_integral_param_le`), also for a parameter in an infinite measure space; this is Fubini's theorem as it is used in Lemma 10.6 of the paper (lines 3585–3612).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelNorm

variable {X : Type*} [MeasurableSpace X]

public theorem isFiniteMeasure_variation (μ : SignedMeasure X) : IsFiniteMeasure μ.variation := by
  rw [← μ.totalVariation_eq_variation, SignedMeasure.totalVariation]
  infer_instance

public theorem posPart_le_variation (μ : SignedMeasure X) : μ.toJordanDecomposition.posPart ≤ μ.variation := by
  rw [← μ.totalVariation_eq_variation, SignedMeasure.totalVariation]
  exact Measure.le_add_right le_rfl

public theorem negPart_le_variation (μ : SignedMeasure X) : μ.toJordanDecomposition.negPart ≤ μ.variation := by
  rw [← μ.totalVariation_eq_variation, SignedMeasure.totalVariation]
  exact Measure.le_add_left le_rfl

private theorem integral_toSigned (ν : Measure X) [IsFiniteMeasure ν] (f : X → ℝ) : ∫ᵛ x, f x ∂•ν.toSignedMeasure = ∫ x, f x ∂ν := by
  have h : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) = (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
    ext
    simp
  rw [h]
  exact VectorMeasure.integral_toSignedMeasure

private theorem integral_sub_toSigned (α β : Measure X) [IsFiniteMeasure α] [IsFiniteMeasure β] {f : X → ℝ} (hα : Integrable f α) (hβ : Integrable f β) :
    ∫ᵛ x, f x ∂•(α.toSignedMeasure - β.toSignedMeasure) = ∫ x, f x ∂α - ∫ x, f x ∂β := by
  rw [VectorMeasure.integral_sub_vectorMeasure (by simpa [VectorMeasure.Integrable] using hα) (by simpa [VectorMeasure.Integrable] using hβ), integral_toSigned,
    integral_toSigned]

public theorem integral_signedDiff (α β : Measure X) [hα' : IsFiniteMeasure α] [hβ' : IsFiniteMeasure β] {f : X → ℝ} (hα : Integrable f α) (hβ : Integrable f β) :
    ∫ᵛ x, f x ∂•(signedDiff α β) = ∫ x, f x ∂α - ∫ x, f x ∂β := by
  rw [signedDiff, dite_eq_left ⟨hα', hβ'⟩]
  exact integral_sub_toSigned α β hα hβ

public theorem integral_jordan (μ : SignedMeasure X) {f : X → ℝ} (h : Integrable f μ.variation) :
    ∫ᵛ x, f x ∂•μ = ∫ x, f x ∂μ.toJordanDecomposition.posPart - ∫ x, f x ∂μ.toJordanDecomposition.negPart := by
  conv_lhs => rw [← μ.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure]
  exact integral_sub_toSigned _ _ (h.mono_measure (posPart_le_variation μ)) (h.mono_measure (negPart_le_variation μ))

public theorem enorm_integral_le (μ : SignedMeasure X) (f : X → ℝ) : ‖∫ᵛ x, f x ∂•μ‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ.variation := by
  refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans ?_
  refine (mul_le_mul_left ?_ _).trans_eq (one_mul _)
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le

/-- Fubini's theorem for a signed measure and a parameter. -/
public theorem enorm_integral_param_le (μ : SignedMeasure X) {Y : Type*} [MeasurableSpace Y] (κ : Measure Y) [SFinite κ] {f : X → Y → ℝ}
    (hf : Integrable (fun p : X × Y => f p.1 p.2) (μ.variation.prod κ)) :
    ‖∫ᵛ x, (∫ y, f x y ∂κ) ∂•μ‖ₑ ≤ ∫⁻ y, ‖∫ᵛ x, f x y ∂•μ‖ₑ ∂κ := by
  have := isFiniteMeasure_variation μ
  have hp : Integrable (fun p : X × Y => f p.1 p.2) (μ.toJordanDecomposition.posPart.prod κ) := hf.mono_measure (Measure.prod_mono (posPart_le_variation μ) le_rfl)
  have hn : Integrable (fun p : X × Y => f p.1 p.2) (μ.toJordanDecomposition.negPart.prod κ) := hf.mono_measure (Measure.prod_mono (negPart_le_variation μ) le_rfl)
  have h1 : ∫ᵛ x, (∫ y, f x y ∂κ) ∂•μ = ∫ y, (∫ x, f x y ∂μ.toJordanDecomposition.posPart) - (∫ x, f x y ∂μ.toJordanDecomposition.negPart) ∂κ := by
    rw [integral_jordan μ hf.integral_prod_left, integral_integral_swap hp, integral_integral_swap hn, integral_sub hp.integral_prod_right hn.integral_prod_right]
  rw [h1]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr_ae ?_)
  filter_upwards [hf.prod_left_ae] with y hy
  rw [integral_jordan μ hy]

/-- Fubini's theorem for a signed measure and two parameters, of which the first is taken out. The hypotheses are bounds that are uniform in the variable of the signed measure. -/
public theorem enorm_integral_triple_le (μ : SignedMeasure X) {C A : Type*} [MeasurableSpace C] [MeasurableSpace A] (κ : Measure C) (ρ : Measure A) [SFinite κ] [SFinite ρ]
    {F : X → C → A → ℝ} {B : ℝ} (hF : StronglyMeasurable fun p : X × (C × A) => F p.1 p.2.1 p.2.2) (h1 : ∀ x a, Integrable (fun c => F x c a) κ)
    (h2 : ∀ x, Integrable (fun a => ∫ c, ‖F x c a‖ ∂κ) ρ) (h3 : ∀ x, ∫ a, (∫ c, ‖F x c a‖ ∂κ) ∂ρ ≤ B) :
    ‖∫ᵛ x, (∫ a, (∫ c, F x c a ∂κ) ∂ρ) ∂•μ‖ₑ ≤ ∫⁻ c, ‖∫ᵛ x, (∫ a, F x c a ∂ρ) ∂•μ‖ₑ ∂κ := by
  have := isFiniteMeasure_variation μ
  have hx (x : X) : Integrable (fun p : C × A => F x p.1 p.2) (κ.prod ρ) := by
    have hm : StronglyMeasurable fun p : C × A => F x p.1 p.2 := hF.comp_measurable measurable_prodMk_left
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    exact ⟨Filter.Eventually.of_forall (h1 x), h2 x⟩
  have hj : Integrable (fun p : X × (C × A) => F p.1 p.2.1 p.2.2) (μ.variation.prod (κ.prod ρ)) := by
    rw [integrable_prod_iff hF.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hx, Integrable.of_bound hF.norm.integral_prod_right'.aestronglyMeasurable B (Filter.Eventually.of_forall fun x => ?_)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), integral_prod_symm _ (hx x).norm]
    exact h3 x
  have h4 : Integrable (fun p : X × C => ∫ a, F p.1 p.2 a ∂ρ) (μ.variation.prod κ) :=
    ((measurePreserving_prodAssoc μ.variation κ ρ).integrable_comp_of_integrable hj).integral_prod_left
  have h5 (x : X) : ∫ a, (∫ c, F x c a ∂κ) ∂ρ = ∫ c, (∫ a, F x c a ∂ρ) ∂κ := (integral_integral_swap (hx x)).symm
  simp only [h5]
  exact enorm_integral_param_le μ κ h4

end Phi44Eps.Proofs.KernelNorm
