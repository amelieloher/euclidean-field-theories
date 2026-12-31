module

public import KPZ.Statements.Foundations.Noise
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# An independent copy of the noise on a product space

Proof of the background statement `KPZ.Foundations.NoiseProduct.Stmt`
(Lemma 8.9, the proof of Lemma 8.12).

A regular white noise composed with a measure preserving map is a regular white noise
(`IsRegularWhiteNoise.comp_measurePreserving`, public). Both projections of a product of probability
spaces preserve the measures, and they are independent.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ

/-- A regular white noise composed with a measure preserving map is a regular white noise. -/
theorem IsRegularWhiteNoise.comp_measurePreserving {l : ℝ≥0∞} {Ω Ω₁ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₁] {P : Measure Ω} {Q : Measure Ω₁} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {π : Ω₁ → Ω} (hπ : MeasurePreserving π Q P) :
    IsRegularWhiteNoise l (fun h p => ξ h (π p)) Q where
  measurable_uncurry := hξ.measurable_uncurry.comp
    (measurable_fst.prodMk (hπ.measurable.comp measurable_snd))
  isGaussianProcess := by
    refine ⟨fun J => ?_⟩
    have hJ := hξ.isGaussianProcess.hasGaussianLaw J
    have hm : Measurable (fun ω => J.restrict (fun h => ξ h ω)) :=
      Measurable.of_eval fun h => hξ.measurable_uncurry.of_uncurry_left
    have := hJ.isGaussian_map
    rw [← hπ.map_eq, Measure.map_map hm hπ.measurable] at this
    exact ⟨(hm.comp hπ.measurable).aemeasurable, this⟩
  integral_eq_zero h := by
    rw [← hξ.integral_eq_zero h, ← hπ.map_eq, integral_map hπ.measurable.aemeasurable
      (hξ.measurable_uncurry.of_uncurry_left).aestronglyMeasurable]
  integral_mul h h' := by
    rw [← hξ.integral_mul h h', ← hπ.map_eq, integral_map hπ.measurable.aemeasurable
      (f := fun ω => ξ h ω * ξ h' ω) ((hξ.measurable_uncurry.of_uncurry_left (x := h)).mul
        (hξ.measurable_uncurry.of_uncurry_left (x := h'))).aestronglyMeasurable]
  continuous_smooth n g hg := hπ.quasiMeasurePreserving.ae (hξ.continuous_smooth n g hg)

/-- **An independent copy of the noise.** On the product of their probability spaces two regular
white noises are regular white noises, and the second is independent of the first factor. -/
theorem Foundations.noiseProduct : KPZ.Foundations.NoiseProduct.Stmt := by
  intro l Ω mΩ P _ ξ hξ Ω' mΩ' P' _ ξ' hξ'
  refine ⟨hξ.comp_measurePreserving measurePreserving_fst,
    hξ'.comp_measurePreserving measurePreserving_snd, ?_⟩
  have h : IndepFun (Prod.fst : Ω × Ω' → Ω) (Prod.snd : Ω × Ω' → Ω') (P.prod P') := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [Measure.map_id']
  refine indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 h) ?_
  refine iSup₂_le fun f _ => ?_
  rintro _ ⟨B, hB, rfl⟩
  exact ⟨ξ' f ⁻¹' B, (hξ'.measurable_uncurry.of_uncurry_left (x := f)) hB, rfl⟩

end KPZ
