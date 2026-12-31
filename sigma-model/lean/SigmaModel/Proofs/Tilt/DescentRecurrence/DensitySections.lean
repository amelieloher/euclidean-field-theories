module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Sections of a weighted composition product

This is the measure-theoretic step used to read the forward observations and words in
`TiltDescentRecurrence` (P2:L5668–5693).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.TiltDescentRecurrence

/-- An almost-sure event under a weighted law of an input, a kernel draw and an independent
coordinate holds under the corresponding weighted draw for almost every input. -/
theorem ae_sections_withDensity {A B W : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace W]
    {μ : Measure A} [SFinite μ] {K : Kernel A B} [IsSFiniteKernel K]
    {ν : Measure W} [SFinite ν] {f : (A × B) × W → ℝ≥0∞} {p : (A × B) × W → Prop}
    (hf : Measurable f) (hp : MeasurableSet {x | p x})
    (h : ∀ᵐ x ∂((μ ⊗ₘ K).prod ν).withDensity f, p x) :
    ∀ᵐ a ∂μ, ∀ᵐ z ∂((K a).prod ν).withDensity (fun z => f ((a, z.1), z.2)),
      p ((a, z.1), z.2) := by
  have h := Measure.ae_ae_of_ae_compProd (Measure.ae_ae_of_ae_prod
    ((ae_withDensity_iff hf).mp h))
  filter_upwards [h] with a ha
  let g : B × W → (A × B) × W := fun z => ((a, z.1), z.2)
  have hg : Measurable g := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  apply (ae_withDensity_iff (hf.comp hg)).mpr
  rw [← Measure.compProd_const]
  have hm : MeasurableSet {z : B × W | f (g z) ≠ 0 → p (g z)} := by
    convert (((hf.comp hg) (measurableSet_singleton 0)).union (hg hp)) using 1
    ext z
    simp [imp_iff_not_or]
  exact (Measure.ae_compProd_iff hm).mpr ha

end SigmaModel.TiltDescentRecurrence
