module

public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Continuity of the conditional update

`CondUpdateContinuous` proves continuity of the resampling integrals in the boundary spins
as used at L7400, with the density of L203–L209 and L239–L241.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg

private theorem continuous_fibre_integral {n t w : ℕ} (Q : Finset (Site t w))
    {μ : Measure (Config Q n)} [IsFiniteMeasure μ] {F : Config (Site t w) n → Config Q n → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous fun η => ∫ q, F η q ∂μ := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ) hF isCompact_univ

private theorem integral_condUpdate_eq {n t w : ℕ} (β : ℝ) (Q : Finset (Site t w))
    (f : C(Config (Site t w) n, ℝ)) (η : Config (Site t w) n) :
    (∫ q, f q ∂condUpdate β Q η) =
      (∫ q, Real.exp (-energyOn β Q (glue Q q η)) * f (glue Q q η) ∂productUnif Q n) /
      (∫ q, Real.exp (-energyOn β Q (glue Q q η)) ∂productUnif Q n) := by
  let weight (q : Config Q n) := Real.exp (-energyOn β Q (glue Q q η))
  have hw : Continuous weight :=
    Real.continuous_exp.comp (((continuous_energyOn β Q).comp (continuous_glue Q η)).neg)
  have hwNonneg (q : Config Q n) : 0 ≤ weight q := (Real.exp_pos _).le
  have hρ : Measurable fun q => ENNReal.ofReal (weight q) := hw.measurable.ennreal_ofReal
  rw [condUpdate, integral_map (continuous_glue Q η).measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  change (∫ q, f (glue Q q η) ∂normalize
    ((productUnif Q n).withDensity fun q => ENNReal.ofReal (weight q))) = _
  rw [normalize, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hρ
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ENNReal.toReal_inv,
    ← integral_eq_lintegral_of_nonneg_ae (.of_forall hwNonneg) hw.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal (hwNonneg _), smul_eq_mul, div_eq_mul_inv]
  exact mul_comm _ _

private theorem partition_pos {n t w : ℕ} (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) {μ : Measure (Config Q n)} [IsFiniteMeasure μ] [NeZero μ] :
    0 < ∫ q, Real.exp (-energyOn β Q (glue Q q η)) ∂μ := by
  have hWeight : Continuous (fun q : Config Q n =>
      Real.exp (-energyOn β Q (glue Q q η))) :=
    Real.continuous_exp.comp (((continuous_energyOn β Q).comp (continuous_glue Q η)).neg)
  exact integral_exp_pos
    (hWeight.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private theorem continuous_weighted_integral {n t w : ℕ} (β : ℝ)
    (Q : Finset (Site t w)) {μ : Measure (Config Q n)} [IsFiniteMeasure μ]
    (f : C(Config (Site t w) n, ℝ)) :
    Continuous (fun η => ∫ q, Real.exp (-energyOn β Q (glue Q q η)) * f (glue Q q η) ∂μ) := by
  let F (η : Config (Site t w) n) (q : Config Q n) :=
    Real.exp (-energyOn β Q (glue Q q η)) * f (glue Q q η)
  have hW := LawKernel.continuous_weight (n := n) β Q
  have hTest := f.continuous.comp (LawKernel.continuous_glue_joint (n := n) Q)
  have hF : Continuous (Function.uncurry F) := hW.mul hTest
  exact continuous_fibre_integral Q (μ := μ) hF

theorem CondUpdateContinuous.proof : CondUpdateContinuous.Stmt := by
  intro n t w hn β Q f
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif Q n) := by unfold productUnif; infer_instance
  have hDen := continuous_fibre_integral Q (μ := productUnif Q n)
    (F := fun η q => Real.exp (-energyOn β Q (glue Q q η)))
    (LawKernel.continuous_weight (n := n) β Q)
  have hNum := continuous_weighted_integral β Q (μ := productUnif Q n) f
  simp_rw [integral_condUpdate_eq β Q f]
  exact hNum.div hDen (fun η => (partition_pos β Q η (μ := productUnif Q n)).ne')

end SigmaModel.Bg
