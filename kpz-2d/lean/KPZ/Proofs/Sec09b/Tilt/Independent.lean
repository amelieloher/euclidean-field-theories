module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Integrating against the independent prior

On the measurable space of the middle noise, coupling with an endpoint kernel
measurable for the independent exterior noise gives the product with the
unconditional endpoint law. This is the conditioning argument in the proof of Lemma 9.20.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TiltProof

public theorem lintegral_independent_kernel
    {Ω E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω}
    (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) (hind : Indep m₁ m₂ P)
    (κ : @Kernel Ω E mΩ mE) [IsMarkovKernel κ]
    (hκ : ∀ B : Set E, MeasurableSet B → Measurable[m₂] fun ω => κ ω B)
    {f : Ω × E → ℝ≥0∞} (hf : Measurable[m₁.prod mE] f) :
    (∫⁻ ω, ∫⁻ z, f (ω, z) ∂κ ω ∂P) =
      ∫⁻ z, (∫⁻ ω, f (ω, z) ∂P) ∂(κ ∘ₘ P) := by
  let μ : @Measure (Ω × E) (m₁.prod mE) :=
    (P ⊗ₘ κ).trim (sup_le_sup (MeasurableSpace.comap_mono h₁) le_rfl)
  let ν : Measure E := κ ∘ₘ P
  have heq : μ = @Measure.prod Ω E m₁ mE (P.trim h₁) ν := by
    let : MeasurableSpace Ω := m₁
    refine Measure.ext_prod fun {A B} hA hB => ?_
    have hA' := h₁ A hA
    rw [show μ (A ×ˢ B) = (P ⊗ₘ κ) (A ×ˢ B) from trim_measurableSet_eq _ (hA.prod hB),
      Measure.compProd_apply_prod hA' hB, Measure.prod_prod, trim_measurableSet_eq _ hA]
    rw [← lintegral_indicator hA']
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      h₁ h₂ hind (show Measurable[m₁] (A.indicator (fun _ => (1 : ℝ≥0∞))) from measurable_one.indicator hA) (hκ B hB)
    have he : (fun ω => A.indicator (fun _ => (1 : ℝ≥0∞)) ω * κ ω B) =
        A.indicator (fun ω => κ ω B) := by
      funext ω
      by_cases hw : ω ∈ A
      · simp only [indicator_of_mem hw, one_mul]
      · simp only [indicator_of_notMem hw, zero_mul]
    rw [he] at hmul
    rw [lintegral_indicator_const hA', one_mul] at hmul
    exact hmul.trans (congrArg (P A * ·) (Measure.bind_apply hB κ.aemeasurable).symm)
  have hfull : Measurable[mΩ.prod mE] f := hf.mono
    (sup_le_sup (MeasurableSpace.comap_mono h₁) le_rfl) le_rfl
  calc
    _ = ∫⁻ q, f q ∂(P ⊗ₘ κ) := (Measure.lintegral_compProd hfull).symm
    _ = ∫⁻ q, f q ∂μ := (lintegral_trim _ hf).symm
    _ = ∫⁻ z, (∫⁻ ω, f (ω, z) ∂(P.trim h₁)) ∂ν := by
      let : MeasurableSpace Ω := m₁
      rw [heq, lintegral_prod_symm _ hf.aemeasurable]
    _ = _ := by
      apply lintegral_congr
      intro z
      let : MeasurableSpace Ω := m₁
      exact lintegral_trim h₁ (hf.comp measurable_prodMk_right)

end KPZ.TiltProof
