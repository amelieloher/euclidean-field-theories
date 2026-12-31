module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Comparing two averaged interpolation integrals

The last term of the recursion in Lemma 11.7, paper line 3718,
uses the rough chain comparison under the interpolation integral.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44.Proofs.Cum

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Comparison of the two measures commutes with integration over the
unit interval when both families have uniformly integrable absolute values. -/
theorem interpolation_signed_difference (μ η : Measure Ω) [SFinite μ] [SFinite η]
    (F : ℝ × Ω → ℝ) (hF : Measurable F) {A B C : ℝ}
    (hμ : ∀ s ∈ Ioc (0 : ℝ) 1, (∫⁻ z, ENNReal.ofReal |F (s,z)| ∂μ) ≤ ENNReal.ofReal A)
    (hη : ∀ s ∈ Ioc (0 : ℝ) 1, (∫⁻ z, ENNReal.ofReal |F (s,z)| ∂η) ≤ ENNReal.ofReal B)
    (h : ∀ s ∈ Ioc (0 : ℝ) 1, |(∫ z, F (s,z) ∂μ) - ∫ z, F (s,z) ∂η| ≤ C) :
    Integrable (fun z => ∫ s in (0 : ℝ)..1, F (s,z)) μ ∧
    Integrable (fun z => ∫ s in (0 : ℝ)..1, F (s,z)) η ∧
    |(∫ z, (∫ s in (0 : ℝ)..1, F (s,z)) ∂μ) -
      ∫ z, (∫ s in (0 : ℝ)..1, F (s,z)) ∂η| ≤ C := by
  let μunit := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hprob : IsProbabilityMeasure μunit := by
    constructor
    simp [μunit, Real.volume_Ioc]
  have hFm : Measurable (fun p => ENNReal.ofReal |F p|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hF)
  have hInt (τ : Measure Ω) [SFinite τ] (K : ℝ)
      (hτ : ∀ s ∈ Ioc (0 : ℝ) 1, (∫⁻ z, ENNReal.ofReal |F (s,z)| ∂τ) ≤ ENNReal.ofReal K) :
      Integrable F (μunit.prod τ) := by
    have hL : (∫⁻ p, ENNReal.ofReal |F p| ∂μunit.prod τ) ≤ ENNReal.ofReal K := by
      rw [lintegral_prod _ hFm.aemeasurable]
      exact (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono hτ)).trans
        (by rw [lintegral_const, measure_univ, mul_one])
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simpa only [Real.enorm_eq_ofReal_abs] using hL.trans_lt ENNReal.ofReal_lt_top
  have hIμ := hInt μ A hμ
  have hIη := hInt η B hη
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  refine ⟨hIμ.integral_prod_right, hIη.integral_prod_right, ?_⟩
  have hSwap (τ : Measure Ω) [SFinite τ] (hi : Integrable F (μunit.prod τ)) :
      (∫ z, (∫ s, F (s,z) ∂μunit) ∂τ) = ∫ s, (∫ z, F (s,z) ∂τ) ∂μunit :=
    (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)
  change |(∫ z, (∫ s, F (s,z) ∂μunit) ∂μ) - ∫ z, (∫ s, F (s,z) ∂μunit) ∂η| ≤ C
  rw [hSwap μ hIμ, hSwap η hIη, ← integral_sub hIμ.integral_prod_left hIη.integral_prod_left,
    ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (integrable_const C)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => by
      simpa only [Real.norm_eq_abs] using h s hs)).trans_eq (by simp)

end Phi44.Proofs.Cum
