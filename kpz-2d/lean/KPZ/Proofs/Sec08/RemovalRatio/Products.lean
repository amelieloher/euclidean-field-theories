module

public import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Products of the disintegrated laws in the doubling argument

Rearrange integrations against the conditional bridge laws of the two independent
paths in Steps 2 and 4 of the proof of Lemma 8.5.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal

/-- Two independently sampled mixtures condition independently on their two
mixing variables. -/
public theorem ratio_prod_comp {A B X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : Kernel A X) (L : Kernel B Y) [IsMarkovKernel K] [IsMarkovKernel L] :
    (K ∘ₘ μ).prod (L ∘ₘ ν) = (K ∥ₖ L) ∘ₘ (μ.prod ν) := by
  rw [Measure.prod_comp_right, Measure.prod_comp_left, Measure.comp_assoc,
    Kernel.parallelComp_comp_parallelComp, Kernel.id_comp, Kernel.comp_id]

/-- Integrating a product of tests on the left and right bridge pairs factors
into two integrations over pairs, even when the four measures differ. -/
public theorem ratio_lintegral_four {A B X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure A) (ν : Measure B) (κ : Measure X) (τ : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure κ] [IsFiniteMeasure τ]
    {F : A × X → ℝ≥0∞} {G : B × Y → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ p : (A × B) × (X × Y), F (p.1.1, p.2.1) * G (p.1.2, p.2.2)
      ∂((μ.prod ν).prod (κ.prod τ))) =
        (∫⁻ p, F p ∂(μ.prod κ)) * (∫⁻ p, G p ∂(ν.prod τ)) := by
  let R (p : (A × B) × (X × Y)) := F (p.1.1, p.2.1) * G (p.1.2, p.2.2)
  have hR : Measurable R :=
    (hF.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
      (hG.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  change (∫⁻ p, R p ∂((μ.prod ν).prod (κ.prod τ))) = _
  rw [lintegral_prod _ hR.aemeasurable, lintegral_prod _ hF.aemeasurable,
    lintegral_prod _ hG.aemeasurable]
  have hrow (p : A × B) :
      (∫⁻ q, R (p, q) ∂(κ.prod τ)) =
        (∫⁻ x, F (p.1, x) ∂κ) * ∫⁻ y, G (p.2, y) ∂τ := by
    have hr : Measurable (fun q => R (p, q)) := hR.comp measurable_prodMk_left
    rw [lintegral_prod _ hr.aemeasurable]
    have hg : Measurable (fun y => G (p.2, y)) := hG.comp measurable_prodMk_left
    have hf : Measurable (fun x => F (p.1, x)) := hF.comp measurable_prodMk_left
    simp_rw [show ∀ x y, R (p, x, y) = F (p.1, x) * G (p.2, y) from fun _ _ => rfl,
      lintegral_const_mul _ hg]
    exact lintegral_mul_const _ hf
  simp_rw [hrow]
  have hg : Measurable (fun b => ∫⁻ y, G (b, y) ∂τ) := hG.lintegral_prod_right'
  have hf : Measurable (fun a => ∫⁻ x, F (a, x) ∂κ) := hF.lintegral_prod_right'
  have hm : Measurable (fun p : A × B => (∫⁻ x, F (p.1, x) ∂κ) * ∫⁻ y, G (p.2, y) ∂τ) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_const_mul _ hg]
  exact lintegral_mul_const _ hf

end KPZ.Removal
