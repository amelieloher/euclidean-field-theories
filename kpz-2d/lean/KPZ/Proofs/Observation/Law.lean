module

public import KPZ.Defs.Observation.Weak
import KPZ.Proofs.Sec10.MeasurementReduction.ObservationTimeLaw
import KPZ.Proofs.Common.ObservationTime

/-!
# Laws of observation times

The facts about a law ν of observation times that the proofs of the measurement expansions use,
the instances β (the combined paper), β_τ (the combined paper, dynamics) and δ_T (papers 1 and 2), and the
identification of the measurements of the original paper and of paper 1 as the instances ν = β and ν = δ₁.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Observation

variable {T : ℝ} {ν : Measure ℝ}

/-- Almost every observation time lies in [0, T]. -/
public theorem IsObservationLaw.ae_mem_Icc (h : IsObservationLaw T ν) :
    ∀ᵐ t ∂ν, t ∈ Icc 0 T :=
  h.ae_mem.mono fun _ ht => Ioc_subset_Icc_self ht

/-- Almost every observation time is positive. -/
public theorem IsObservationLaw.ae_pos (h : IsObservationLaw T ν) : ∀ᵐ t ∂ν, 0 < t :=
  h.ae_mem.mono fun _ ht => ht.1

/-- The law gives no mass to the complement of [0, T]. -/
public theorem IsObservationLaw.measure_compl_Icc (h : IsObservationLaw T ν) :
    ν (Icc 0 T)ᶜ = 0 :=
  ae_iff.mp h.ae_mem_Icc

/-- The identity is integrable. -/
public theorem IsObservationLaw.integrable_id (h : IsObservationLaw T ν) :
    Integrable (fun t : ℝ => t) ν := by
  let := h.isProbabilityMeasure
  refine (integrable_const T).mono continuous_id.aestronglyMeasurable ?_
  filter_upwards [h.ae_mem] with t ht
  rw [Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg (ht.1.le.trans ht.2)]
  exact ht.2

/-- The mean observation time is positive. -/
public theorem IsObservationLaw.meanTime_pos (h : IsObservationLaw T ν) : 0 < meanTime ν := by
  let := h.isProbabilityMeasure
  unfold meanTime
  apply (integral_pos_iff_support_of_nonneg_ae (h.ae_pos.mono fun _ ht => ht.le)
    h.integrable_id).2
  have hs : Ioi (0 : ℝ) ⊆ Function.support (fun t : ℝ => t) := fun t ht => ht.ne'
  have h1 : ν (Ioi (0 : ℝ)) = 1 := by
    rw [← prob_compl_eq_zero_iff measurableSet_Ioi]
    exact ae_iff.mp h.ae_pos
  calc (0 : ℝ≥0∞) < ν (Ioi (0 : ℝ)) := by rw [h1]; exact one_pos
    _ ≤ _ := measure_mono hs

/-- The mean observation time is at most T. -/
public theorem IsObservationLaw.meanTime_le (h : IsObservationLaw T ν) : meanTime ν ≤ T := by
  let := h.isProbabilityMeasure
  unfold meanTime
  have hb := integral_mono_ae h.integrable_id (integrable_const T)
    (h.ae_mem.mono fun _ ht => ht.2)
  rwa [integral_const, probReal_univ, one_smul] at hb

/-- The Dirac law at a positive time T. -/
public theorem isObservationLaw_dirac (hT : 0 < T) : IsObservationLaw T (Measure.dirac T) where
  isProbabilityMeasure := inferInstance
  ae_mem := (ae_dirac_iff measurableSet_Ioc).2 ⟨hT, le_rfl⟩

private theorem observationTimeLaw_ae_pos : ∀ᵐ t ∂observationTimeLaw, 0 < t := by
  rw [observationTimeLaw, ae_add_measure_iff]
  constructor
  · apply (Measure.ae_mono' (withDensity_absolutelyContinuous _ _))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ht.1
  · rw [ae_iff]
    change (ENNReal.ofReal (Real.exp (-1)) • Measure.dirac (1 : ℝ)) (Ioi 0)ᶜ = 0
    rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_Ioi.compl)]
    norm_num

/-- The law β of the original paper (the minimum of one and a mean-one exponential time). -/
public theorem isObservationLaw_beta : IsObservationLaw 1 observationTimeLaw where
  isProbabilityMeasure := Foundations.observationTimeLawFacts.1
  ae_mem := by
    filter_upwards [ae_iff.mpr Foundations.observationTimeLawFacts.2.1, observationTimeLaw_ae_pos]
      with t ht hp
    exact ⟨hp, ht.2⟩

/-- The law β_τ of the original paper (the image of β under t ↦ τ t), for τ > 0. -/
public theorem isObservationLaw_scaled {τ : ℝ} (hτ : 0 < τ) :
    IsObservationLaw τ (scaledObservationTimeLaw τ) where
  isProbabilityMeasure := scaledObservationTimeLaw_probability τ
  ae_mem := by
    rw [scaledObservationTimeLaw]
    apply (ae_map_iff (p := fun t => t ∈ Ioc 0 τ)
      (show AEMeasurable (fun t : ℝ => τ * t) observationTimeLaw from (by fun_prop))
      measurableSet_Ioc).2
    filter_upwards [isObservationLaw_beta.ae_mem] with t ht
    exact ⟨mul_pos hτ ht.1, mul_le_of_le_one_right hτ.le ht.2⟩

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The normalisation b_β is that of the original paper. -/
public theorem pointVarianceNormalization_beta (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) :
    pointVarianceNormalization observationTimeLaw η d l = KPZ.pointVarianceNormalization η d l :=
  rfl

/-- The mean time c_β is that of the original paper. -/
public theorem meanTime_beta : meanTime observationTimeLaw = meanObservationTime := rfl

/-- The point variance at ν = β is that of the original paper. -/
public theorem pointVariance_beta (η : Mollifier) (d v : ℝ) (μ : Measure Height)
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) :
    pointVariance observationTimeLaw η d v μ P ξ = KPZ.pointVariance η d v μ P ξ := rfl

/-- The noise at ν = β is that of the original paper. -/
public theorem measuredNoise_beta (η : Mollifier) (d v : ℝ) (μ : Measure Height)
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) :
    measuredNoise observationTimeLaw η d v μ P ξ = KPZ.measuredNoise η d v μ P ξ := rfl

/-- The coupling at ν = β is that of the original paper. -/
public theorem measuredCoupling_beta (η : Mollifier) (d v : ℝ) (μ : Measure Height)
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) :
    measuredCoupling observationTimeLaw η d v μ P ξ = KPZ.measuredCoupling η d v μ P ξ := rfl

/-- At ν = δ₁ the point-variance normalisation is K_1(0). -/
public theorem pointVarianceNormalization_dirac (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) :
    pointVarianceNormalization (Measure.dirac 1) η d l = linearSmoothedCovariance η d l 1 0 := by
  rw [pointVarianceNormalization, integral_dirac]

/-- At ν = δ₁ the mean time is one. -/
public theorem meanTime_dirac : meanTime (Measure.dirac 1) = 1 := by
  rw [meanTime, integral_dirac]

end KPZ.Observation

namespace KPZ.Weak

open Observation

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The paper-1 variance is the instance ν = δ₁. -/
public theorem pointVariance_eq_dirac (η : Mollifier) (d v : ℝ) (μ : Measure Height)
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) :
    pointVariance η d v μ P ξ = Observation.pointVariance (Measure.dirac 1) η d v μ P ξ := by
  rw [Observation.pointVariance, pointVarianceNormalization_dirac, integral_dirac, pointVariance]

/-- The paper-1 noise is the instance ν = δ₁. -/
public theorem measuredNoise_eq_dirac (η : Mollifier) (d v : ℝ) (μ : Measure Height)
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) :
    measuredNoise η d v μ P ξ = Observation.measuredNoise (Measure.dirac 1) η d v μ P ξ := by
  rw [Observation.measuredNoise, meanTime_dirac, integral_dirac, div_one, measuredNoise]

/-- The paper-1 coupling Q/N³ is 2π times the coupling at ν = δ₁ in the normalisation of the original paper. -/
public theorem measuredCoupling_eq (η : Mollifier) (d v : ℝ) (μ : Measure Height)
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) :
    measuredCoupling η d v μ P ξ =
      2 * Real.pi * Observation.measuredCoupling (Measure.dirac 1) η d v μ P ξ := by
  rw [Observation.measuredCoupling, ← measuredNoise_eq_dirac, measuredCoupling, ← mul_div_assoc,
    mul_div_mul_left _ _ (by positivity : (2 * Real.pi) ≠ 0)]

end KPZ.Weak
