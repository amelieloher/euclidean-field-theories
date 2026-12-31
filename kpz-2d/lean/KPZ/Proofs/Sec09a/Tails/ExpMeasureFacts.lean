module

public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Facts about the exponential law of mean one

For `μ = expMeasure 1` (Mathlib): `μ[t, ∞) = e^{-t}` for `t ≥ 0`, `μ[t, ∞) > 0` for every `t`,
`μ[0, ∞) = 1`, and `E ~ μ` is integrable with mean one. Used by `KPZ.exponentialTail_partA`
and `KPZ.exponentialTail_partB` (Lemma 9.2).
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace KPZ.Tails

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

private theorem expMeasure_one_eq : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl

instance : NullSingletonClass (expMeasure 1) := by
  rw [expMeasure_one_eq]
  infer_instance

theorem expMeasure_Ici_real {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure 1).real (Ici t) = Real.exp (-t) := by
  have h1 : (expMeasure 1).real (Ici t) = 1 - (expMeasure 1).real (Iio t) := by
    rw [show Ici t = (Iio t)ᶜ from compl_Iio.symm, probReal_compl_eq_one_sub measurableSet_Iio]
  have h2 : (expMeasure 1).real (Iio t) = cdf (expMeasure 1) t := by
    rw [measureReal_congr Iio_ae_eq_Iic, cdf_eq_real]
  rw [h1, h2, cdf_expMeasure_eq one_pos]
  simp [ht]

theorem expMeasure_Ici_zero : (expMeasure 1) (Ici 0) = 1 := by
  have := expMeasure_Ici_real (le_refl (0 : ℝ))
  rw [neg_zero, Real.exp_zero] at this
  have h := measureReal_def (expMeasure 1) (Ici (0 : ℝ))
  rw [this] at h
  have hne : (expMeasure 1) (Ici (0 : ℝ)) ≠ ⊤ := measure_ne_top _ _
  exact (ENNReal.toReal_eq_one_iff _).1 h.symm

theorem expMeasure_Ici_pos (t : ℝ) : 0 < (expMeasure 1) (Ici t) := by
  have h : 0 < (expMeasure 1).real (Ici (max t 0)) := by
    rw [expMeasure_Ici_real (le_max_right _ _)]
    exact Real.exp_pos _
  have h2 : (expMeasure 1).real (Ici (max t 0)) ≤ (expMeasure 1).real (Ici t) :=
    measureReal_mono (Ici_subset_Ici.2 (le_max_left _ _))
  have := h.trans_le h2
  exact (ENNReal.toReal_pos_iff.1 this).1

private theorem measurable_exponentialPDF : Measurable (exponentialPDF 1) :=
  (measurable_exponentialPDFReal 1).ennreal_ofReal

private theorem expPDF_smul (x : ℝ) : (exponentialPDF 1 x).toReal • x =
    (Ici (0 : ℝ)).indicator (fun x => Real.exp (-x) * x) x := by
  by_cases hx : 0 ≤ x
  · rw [exponentialPDF_of_nonneg hx, indicator_of_mem (show x ∈ Ici 0 from hx),
      ENNReal.toReal_ofReal (by positivity)]
    simp
  · rw [exponentialPDF_of_neg (not_le.1 hx), indicator_of_notMem (show x ∉ Ici 0 from hx)]
    simp

private theorem integrableOn_exp_mul : IntegrableOn (fun x : ℝ => Real.exp (-x) * x) (Ioi 0) := by
  have := Real.GammaIntegral_convergent (s := 2) two_pos
  refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
  norm_num

/-- `E ~ Exp(1)` is integrable. -/
theorem integrable_id_expMeasure : Integrable (fun x : ℝ => x) (expMeasure 1) := by
  rw [expMeasure_one_eq,
    integrable_withDensity_iff_integrable_smul' measurable_exponentialPDF
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp_rw [expPDF_smul]
  rw [integrable_indicator_iff measurableSet_Ici, IntegrableOn,
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  exact integrableOn_exp_mul

/-- The mean of `Exp(1)` is one. -/
theorem integral_id_expMeasure : ∫ x, x ∂(expMeasure 1) = 1 := by
  rw [expMeasure_one_eq, integral_withDensity_eq_integral_toReal_smul
    measurable_exponentialPDF (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp_rw [expPDF_smul]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1) two_pos one_pos
  simp only [one_mul, div_one, Real.one_rpow, Real.Gamma_two, mul_one] at this
  rw [← this]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  norm_num
  ring

end KPZ.Tails
