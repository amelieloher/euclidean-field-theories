module

public import Phi44Eps.Defs.S1112.SignedMeasures
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Phi44Eps.Proofs.S10.Calculus.Signed

/-!
# Integration of a finite family of signed measures

Paper lines 4475 and 4484. Integrate the positive and negative kernels as
positive measure mixtures and take their difference. The bound by the
integral of total variation can then be checked on measurable sets.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace Phi44Eps.Proofs.Bounds

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem integral_comp_measure (κ : Measure X) [IsFiniteMeasure κ] (p : Kernel X Y) [IsFiniteKernel p]
    {f : Y → ℝ} (hf : Measurable f) (M : ℝ) (hM : ∀ x, |f x| ≤ M) :
    Integrable (fun t => ∫ y, f y ∂p t) κ ∧ (∫ y, f y ∂(p ∘ₘ κ)) = ∫ t, ∫ y, f y ∂p t ∂κ := by
  have hi : Integrable f (p ∘ₘ κ) := .of_bound hf.aestronglyMeasurable M (.of_forall hM)
  rw [Measure.comp_eq_comp_const_apply] at hi
  exact ⟨hi.integral_comp, by rw [Measure.comp_eq_comp_const_apply]; exact Kernel.integral_comp hi⟩

/-- The pairing with an integrated signed measure is the integral of the pairings. -/
public theorem signed_mix_integral (κ : Measure X) [IsFiniteMeasure κ] (p n : Kernel X Y) [IsFiniteKernel p] [IsFiniteKernel n]
    {f : Y → ℝ} (hf : Measurable f) (M : ℝ) (hM : ∀ x, |f x| ≤ M) :
    Integrable (fun t => ∫ᵛ y, f y ∂•signedDiff (p t) (n t)) κ ∧
      (∫ᵛ y, f y ∂•signedDiff (p ∘ₘ κ) (n ∘ₘ κ)) = ∫ t, ∫ᵛ y, f y ∂•signedDiff (p t) (n t) ∂κ := by
  have hi (ρ : Measure Y) [IsFiniteMeasure ρ] : Integrable f ρ := .of_bound hf.aestronglyMeasurable M (.of_forall hM)
  have he (t : X) : (∫ᵛ y, f y ∂•signedDiff (p t) (n t)) = (∫ y, f y ∂p t) - ∫ y, f y ∂n t :=
    KernelNorm.integral_signedDiff _ _ (hi _) (hi _)
  obtain ⟨hp, hp'⟩ := integral_comp_measure κ p hf M hM
  obtain ⟨hn, hn'⟩ := integral_comp_measure κ n hf M hM
  simp_rw [he]
  refine ⟨hp.sub hn, ?_⟩
  rw [KernelNorm.integral_signedDiff _ _ (hi _) (hi _), hp', hn', integral_sub hp hn]

private theorem signed_indicator (D : SignedMeasure Y) (A : Set Y) (hA : MeasurableSet A) :
    ∫ᵛ x, A.indicator (fun _ => (1 : ℝ)) x ∂•D = D A := by
  have := KernelNorm.isFiniteMeasure_variation D
  rw [KernelNorm.integral_jordan D ((integrable_const 1).indicator hA), integral_indicator_const _ hA, integral_indicator_const _ hA, D.apply_eq_posPart_real_sub_negPart_real hA]
  simp

public theorem signed_mix_apply (κ : Measure X) [IsFiniteMeasure κ] (p n : Kernel X Y) [IsFiniteKernel p] [IsFiniteKernel n]
    (A : Set Y) (hA : MeasurableSet A) :
    Integrable (fun t => signedDiff (p t) (n t) A) κ ∧
      signedDiff (p ∘ₘ κ) (n ∘ₘ κ) A = ∫ t, signedDiff (p t) (n t) A ∂κ := by
  have hM (x : Y) : |A.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by by_cases h : x ∈ A <;> simp [h]
  have hh := signed_mix_integral κ p n (measurable_const.indicator hA) 1 hM
  simpa only [signed_indicator _ A hA] using hh

/-- A pointwise bound on the total variation may be integrated without any
measurability assumption on the Jordan decompositions of a family. -/
public theorem signed_mix_variation (κ : Measure X) [IsFiniteMeasure κ] (p n : Kernel X Y) [IsFiniteKernel p] [IsFiniteKernel n]
    {B : X → ℝ} (hB : Integrable B κ)
    (hb : ∀ᵐ t ∂κ, (signedDiff (p t) (n t)).variation univ ≤ ENNReal.ofReal (B t)) (hB0 : ∀ᵐ t ∂κ, 0 ≤ B t) :
    (signedDiff (p ∘ₘ κ) (n ∘ₘ κ)).variation univ ≤ ENNReal.ofReal (2 * ∫ t, B t ∂κ) := by
  have hset (A : Set Y) (hA : MeasurableSet A) : ‖signedDiff (p ∘ₘ κ) (n ∘ₘ κ) A‖ₑ ≤ ENNReal.ofReal (∫ t, B t ∂κ) := by
    obtain ⟨hi, he⟩ := signed_mix_apply κ p n A hA
    rw [he, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    refine abs_integral_le_integral_abs.trans (integral_mono_ae hi.abs hB ?_)
    filter_upwards [hb, hB0] with t ht ht0
    have hh := (VectorMeasure.enorm_measure_le_variation (signedDiff (p t) (n t)) A).trans ((measure_mono (subset_univ A)).trans ht)
    rw [← ofReal_norm] at hh
    exact (ENNReal.ofReal_le_ofReal_iff ht0).mp hh
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  refine le_of_forall_lt fun a ha => ?_
  obtain ⟨A, -, hA, h1⟩ := (signedDiff (p ∘ₘ κ) (n ∘ₘ κ)).exists_subset_lt_enorm_apply_of_lt_variation MeasurableSet.univ ha
  exact h1.trans_le (mul_le_mul_right (hset A hA) 2)

/-- The positive majorant for the variation of a mixture. -/
public theorem signed_mix_majorant (κ : Measure X) [IsFiniteMeasure κ] (p n : Kernel X Y) [IsFiniteKernel p] [IsFiniteKernel n] :
    (signedDiff (p ∘ₘ κ) (n ∘ₘ κ)).variation ≤ p ∘ₘ κ + n ∘ₘ κ := by
  rw [signedDiff, dite_eq_left ⟨inferInstance, inferInstance⟩]
  exact VectorMeasure.variation_sub_le.trans_eq (by rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure])

end Phi44Eps.Proofs.Bounds
