module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Averaging the interpolation error

The lower-integral bound of Lemma 11.1(iii) is used under the
parameter integrals in Lemma 11.7, paper lines 3718–3722.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44.Proofs.Cum

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A uniform lower-integral bound suffices to interchange the
expectation and the interpolation integral. -/
theorem interpolation_average_bound (μ : Measure Ω) [SFinite μ]
    (F : ℝ × Ω → ℝ) (hF : Measurable F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s ∈ Ioc (0 : ℝ) 1, (∫⁻ z, ENNReal.ofReal |F (s,z)| ∂μ) ≤ ENNReal.ofReal C) :
    Integrable (fun z => ∫ s in (0 : ℝ)..1, F (s,z)) μ ∧
      (∫ z, |∫ s in (0 : ℝ)..1, F (s,z)| ∂μ) ≤ C := by
  let μunit := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hprob : IsProbabilityMeasure μunit := by
    constructor
    simp [μunit, Real.volume_Ioc]
  have hFm : Measurable (fun p => ENNReal.ofReal |F p|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hF)
  have hL : (∫⁻ p, ENNReal.ofReal |F p| ∂μunit.prod μ) ≤ ENNReal.ofReal C := by
    rw [lintegral_prod _ hFm.aemeasurable]
    exact (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono h)).trans
      (by rw [lintegral_const, measure_univ, mul_one])
  have hI : Integrable F (μunit.prod μ) := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simpa only [Real.enorm_eq_ofReal_abs] using hL.trans_lt ENNReal.ofReal_lt_top
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  refine ⟨hI.integral_prod_right, ?_⟩
  have hnorm : (∫ p, ‖F p‖ ∂μunit.prod μ) ≤ C := by
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    rw [ofReal_integral_eq_lintegral_ofReal hI.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
    simpa only [Real.norm_eq_abs] using hL
  change (∫ z, |∫ s, F (s,z) ∂μunit| ∂μ) ≤ C
  have hle : (∫ z, |∫ s, F (s,z) ∂μunit| ∂μ) ≤ ∫ z, (∫ s, ‖F (s,z)‖ ∂μunit) ∂μ := by
    apply integral_mono hI.integral_prod_right.abs hI.norm.integral_prod_right
    intro z
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := μunit) (fun s => F (s,z)))
  exact hle.trans ((integral_prod_symm _ hI.norm).symm.trans_le hnorm)

end Phi44.Proofs.Cum
