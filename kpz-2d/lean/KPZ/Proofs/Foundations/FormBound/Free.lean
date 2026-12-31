module

public import KPZ.Defs.Semigroup
import KPZ.Proofs.Foundations.FeynmanKac.Laws
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Sec08.Resolvent.ParticleHeat

/-!
# Free heat contraction

The free part of the semigroup in Lemma 8.4 preserves mass
in either variable. Jensen's inequality and Tonelli give its lower-integral L² bound.
The normalization of the planar kernel is adapted from Critical2DKPZ,
`Critical2DKPZ.integral_heatKernel` and `Critical2DKPZ.integrable_heatKernel`.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations.FormBound

private theorem prob_square {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {g : E → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x ∂μ) ^ 2 ≤ ∫⁻ x, g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (Real.holderConjugate_iff.mpr (by norm_num : 1 < (2 : ℝ) ∧ (2 : ℝ)⁻¹ + 2⁻¹ = 1))
    hg.aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply, mul_one,
    ENNReal.one_rpow, lintegral_const, measure_univ] at h
  have h' := pow_le_pow_left' h 2
  have hr (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hr] at h'
  simpa only [ENNReal.rpow_two] using h'

private theorem markov_sq_lintegral_le {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [SFinite ν] (q : E → E → ℝ≥0∞)
    (hm : Measurable (Function.uncurry q))
    (hy : ∀ x, ∫⁻ y, q x y ∂ν = 1) (hx : ∀ y, ∫⁻ x, q x y ∂ν = 1)
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, (∫⁻ y, q x y * g y ∂ν) ^ 2 ∂ν ≤ ∫⁻ y, g y ^ 2 ∂ν := by
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, q x y * g y ^ 2 ∂ν) ∂ν := by
      refine lintegral_mono fun x => ?_
      let μ := ν.withDensity (q x)
      have hμ : IsProbabilityMeasure μ := ⟨by
        dsimp only [μ]
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hy]⟩
      have hqx : Measurable (q x) := hm.comp measurable_prodMk_left
      have h := prob_square μ hg
      dsimp only [μ] at h
      rw [lintegral_withDensity_eq_lintegral_mul _ hqx hg,
        lintegral_withDensity_eq_lintegral_mul _ hqx (hg.pow_const 2)] at h
      exact h
    _ = _ := by
      rw [lintegral_lintegral_swap (by exact (hm.mul ((hg.comp measurable_snd).pow_const 2)).aemeasurable)]
      refine lintegral_congr fun y => ?_
      have hqy : Measurable (fun x => q x y) := hm.comp measurable_prodMk_right
      rw [lintegral_mul_const _ hqy, hx, one_mul]

/-- The drifted free kernel is an L² contraction for nonnegative measurable input. -/
public theorem free_sq_lintegral_le {n : ℕ} (α : Fin n → Plane) {t : ℝ} (ht : 0 < t)
    {g : (Fin n → Plane) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : Fin n → Plane, (∫⁻ y : Fin n → Plane, (∏ i, ENNReal.ofReal (heatKernel t (y i - x i - t • α i))) * g y) ^ 2 ≤
      ∫⁻ y, g y ^ 2 := by
  let q (x y : Fin n → Plane) := ∏ i, ENNReal.ofReal (heatKernel t (y i - x i - t • α i))
  have hm : Measurable (Function.uncurry q) := by
    unfold q Function.uncurry heatKernel
    fun_prop
  have hy (x : Fin n → Plane) : ∫⁻ y, q x y = 1 := by
    simpa only [q, sub_sub, Pi.add_apply, Pi.smul_apply] using
      KPZ.resolvent_lintegral_particle_heat ht (x + t • α)
  have hx (y : Fin n → Plane) : ∫⁻ x, q x y = 1 := by
    convert KPZ.resolvent_lintegral_particle_heat ht (y - t • α) using 2
    funext x
    refine Finset.prod_congr rfl fun i _ => ?_
    have he : y i - x i - t • α i = -(x i - (y i - t • α i)) := by abel
    simp only [he, Pi.sub_apply, Pi.smul_apply, heatKernel, norm_neg]
  exact markov_sq_lintegral_le volume q hm hy hx hg

end KPZ.Foundations.FormBound
