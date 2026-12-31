module

public import KPZ.Statements.Sec10.MeasurementReduction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The truncated exponential observation law of Definition 2.1. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations

private theorem observationTimeLaw_apply {s : Set ℝ} (hs : MeasurableSet s) :
    observationTimeLaw s =
      (∫⁻ t in s, ENNReal.ofReal (Real.exp (-t)) ∂volume.restrict (Ioo 0 1)) +
        ENNReal.ofReal (Real.exp (-1)) * s.indicator (1 : ℝ → ℝ≥0∞) 1 := by
  rw [observationTimeLaw, Measure.add_apply, withDensity_apply _ hs, Measure.smul_apply,
    Measure.dirac_apply' _ hs, smul_eq_mul]

public theorem observationTimeLawFacts : ObservationTimeLawFacts.Stmt := by
  have hexp : Continuous (fun t : ℝ => Real.exp (-t)) := Real.continuous_exp.comp continuous_neg
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioo 0 1) :=
    hexp.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hmass : (∫ t in Ioo (0 : ℝ) 1, Real.exp (-t)) = 1 - Real.exp (-1) := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_neg, integral_exp, neg_zero, Real.exp_zero]
  have hmass_nonneg : 0 ≤ 1 - Real.exp (-1) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have hprob : IsProbabilityMeasure observationTimeLaw := by
    constructor
    rw [observationTimeLaw_apply MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun t => (Real.exp_pos (-t)).le),
      hmass, indicator_of_mem (mem_univ _) _, Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add hmass_nonneg (Real.exp_pos _).le, sub_add_cancel,
      ENNReal.ofReal_one]
  have hsupp : observationTimeLaw (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [observationTimeLaw_apply isClosed_Icc.measurableSet.compl,
      Measure.restrict_restrict isClosed_Icc.measurableSet.compl]
    have he : (Icc (0 : ℝ) 1)ᶜ ∩ Ioo 0 1 = ∅ :=
      disjoint_iff_inter_eq_empty.mp (disjoint_compl_left_iff_subset.mpr Ioo_subset_Icc_self)
    rw [he, Measure.restrict_empty, lintegral_zero_measure,
      indicator_of_notMem (by simp : (1 : ℝ) ∉ (Icc 0 1)ᶜ), mul_zero, add_zero]
  have hatom : observationTimeLaw ({1} : Set ℝ) = ENNReal.ofReal (Real.exp (-1)) := by
    rw [observationTimeLaw_apply (measurableSet_singleton _),
      Measure.restrict_restrict (measurableSet_singleton _)]
    have he : ({1} : Set ℝ) ∩ Ioo 0 1 = ∅ := by simp
    rw [he, Measure.restrict_empty, lintegral_zero_measure, indicator_of_mem (mem_singleton _),
      Pi.one_apply, mul_one, zero_add]
  have hae : ∀ᵐ t ∂observationTimeLaw, t ∈ Icc (0 : ℝ) 1 := ae_iff.mpr hsupp
  have ht : Integrable (fun t : ℝ => t) observationTimeLaw := by
    refine (integrable_const (1 : ℝ)).mono continuous_id.aestronglyMeasurable ?_
    exact hae.mono fun t ht => by simpa only [Real.norm_of_nonneg ht.1, norm_one] using ht.2
  refine ⟨hprob, hsupp, hatom, ht, ?_⟩
  apply (integral_pos_iff_support_of_nonneg_ae (hae.mono fun _ ht => ht.1) ht).2
  have hsub : ({1} : Set ℝ) ⊆ Function.support (fun t : ℝ => t) := by simp
  exact (calc
    0 < observationTimeLaw ({1} : Set ℝ) := by rw [hatom]; exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    _ ≤ _ := measure_mono hsub)

end KPZ.Foundations
