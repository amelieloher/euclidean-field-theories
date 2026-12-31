module

public import KPZ.Proofs.Foundations.Flow.KernelBound.Partial
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging the endpoint increments

The increment identity is first proved on each parameter section, then transferred
to almost every noise sample by Fubini. A bound on the joint first moment along
the segment supplies the integrability required to exchange the two integrals.
-/

public section

open MeasureTheory Set
open scoped ENNReal Interval

namespace KPZ.Foundations.KernelProof

variable {B Ω : Type*} [MeasurableSpace B] [MeasurableSpace Ω]
variable {μ : Measure B} {P : Measure Ω} [SigmaFinite μ] [SigmaFinite P]

private theorem integrable_interval_sections {h : ℝ} {D : ℝ≥0∞}
    {G : ℝ → B → Ω → ℝ} (hG : Measurable (fun q : ℝ × (Ω × B) => G q.1 q.2.2 q.2.1))
    (hD : D ≠ ∞)
    (hbound : ∀ θ, (∫⁻ q : Ω × B, ‖G θ q.2 q.1‖ₑ ∂P.prod μ) ≤ D) :
    ∀ᵐ ω ∂P, Integrable (fun q : ℝ × B => G q.1 q.2 ω)
      ((volume.restrict (uIoc 0 h)).prod μ) := by
  let ν := (volume : Measure ℝ).restrict (uIoc 0 h)
  let : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
  let H (q : ℝ × (Ω × B)) := G q.1 q.2.2 q.2.1
  have hint : Integrable H (ν.prod (P.prod μ)) := by
    refine ⟨hG.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_prod _ hG.enorm.aemeasurable]
    calc
      _ ≤ ∫⁻ _ : ℝ, D ∂ν := lintegral_mono hbound
      _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top hD.lt_top (measure_lt_top ν _)
  let e : (Ω × ℝ) × B ≃ᵐ (ℝ × Ω) × B :=
    MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl B)
  have he : MeasurePreserving e ((P.prod ν).prod μ) ((ν.prod P).prod μ) := by
    refine ⟨e.measurable, ?_⟩
    change Measure.map (Prod.map Prod.swap id) ((P.prod ν).prod μ) = _
    rw [← Measure.map_prod_map _ _ measurable_swap measurable_id,
      Measure.map_id, Measure.prod_swap]
  let e' : (Ω × ℝ) × B ≃ᵐ ℝ × (Ω × B) := e.trans MeasurableEquiv.prodAssoc
  have he' : MeasurePreserving e' ((P.prod ν).prod μ) (ν.prod (P.prod μ)) :=
    (measurePreserving_prodAssoc ν P μ).comp he
  have hf : Integrable (fun q : Ω × (ℝ × B) => G q.2.1 q.2.2 q.1)
      (P.prod (ν.prod μ)) := by
    apply ((measurePreserving_prodAssoc P ν μ).integrable_comp_emb
      MeasurableEquiv.prodAssoc.measurableEmbedding).1
    exact (he'.integrable_comp_emb e'.measurableEmbedding).2 hint
  exact hf.prod_right_ae

/-- An absolutely integrable increment identity is preserved by averaging its parameter. -/
theorem ae_integral_increment {h : ℝ} {D : ℝ≥0∞} {F₀ F₁ : Ω → B → ℝ}
    {G : ℝ → B → Ω → ℝ}
    (hm₀ : Measurable (Function.uncurry F₀)) (hm₁ : Measurable (Function.uncurry F₁))
    (hint₀ : Integrable (Function.uncurry F₀) (P.prod μ))
    (hint₁ : Integrable (Function.uncurry F₁) (P.prod μ))
    (hmG : Measurable (fun q : ℝ × (Ω × B) => G q.1 q.2.2 q.2.1)) (hD : D ≠ ∞)
    (hbound : ∀ θ, (∫⁻ q : Ω × B, ‖G θ q.2 q.1‖ₑ ∂P.prod μ) ≤ D)
    (hincr : ∀ b, ∀ᵐ ω ∂P, F₁ ω b - F₀ ω b = ∫ θ in 0..h, G θ b ω) :
    ∀ᵐ ω ∂P, (∫ b, F₁ ω b ∂μ) - (∫ b, F₀ ω b ∂μ) =
      ∫ θ in 0..h, ∫ b, G θ b ω ∂μ := by
  have hMG : Measurable (fun p : (Ω × B) × ℝ => G p.2 p.1.2 p.1.1) :=
    hmG.comp measurable_swap
  have hMGint : Measurable (fun p : Ω × B => ∫ θ in 0..h, G θ p.2 p.1) := by
    simp_rw [intervalIntegral]
    exact hMG.stronglyMeasurable.integral_prod_right'.measurable.sub
      hMG.stronglyMeasurable.integral_prod_right'.measurable
  have hswap := (Measure.ae_ae_comm (μ := P) (ν := μ)
    (p := fun ω b => F₁ ω b - F₀ ω b = ∫ θ in 0..h, G θ b ω)
    (measurableSet_eq_fun (hm₁.sub hm₀) hMGint)).2 (ae_of_all _ hincr)
  filter_upwards [hswap, hint₀.prod_right_ae, hint₁.prod_right_ae,
    integrable_interval_sections hmG hD hbound (h := h)] with ω he hi₀ hi₁ hGi
  change Integrable (F₀ ω) μ at hi₀
  change Integrable (F₁ ω) μ at hi₁
  rw [← integral_sub hi₁ hi₀, integral_congr_ae he]
  exact (intervalIntegral_integral_swap hGi).symm

end KPZ.Foundations.KernelProof
