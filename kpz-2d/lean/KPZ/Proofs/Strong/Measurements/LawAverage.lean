module

public import KPZ.Defs.Observation.Measurements
public import KPZ.Proofs.Strong.Measurements.Integrals
import KPZ.Proofs.Observation.Law

/-!
# Averages over a law of observation times with an atom at one

If a function of the observation time is bounded on `[0, 1]` and bounded below at the time one,
its average over a law ν of times in `(0, 1]` with `ν{1} ≥ a₀` is bounded, and at least `a₀` times
the value at one. This replaces the atom of β used in the proofs of the original paper
(`time_bounds`, `Proofs/Sec10/LargeRadii/Covariance.lean`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Strong.MeasurementsProof

open KPZ.Observation

/-- Bounds for the average over ν of a function `X` of the observation time that agrees with a
measurable function for `t ≥ 0`. -/
public theorem law_average_bounds {ν : Measure ℝ} (hν : IsObservationLaw 1 ν) {a₀ : ℝ}
    (ha₀ : 0 ≤ a₀) (hatom : ENNReal.ofReal a₀ ≤ ν {1}) {X f : ℝ → ℝ} (hf : Measurable f)
    (hXf : ∀ t, 0 ≤ t → X t = f t) {lo hi : ℝ} (hb : ∀ t ∈ Icc (0 : ℝ) 1, X t ∈ Icc 0 hi)
    (hlo : lo ≤ X 1) :
    a₀ * lo ≤ ∫ t, X t ∂ν ∧ ∫ t, X t ∂ν ≤ hi := by
  let := hν.isProbabilityMeasure
  have hae := hν.ae_mem_Icc
  have hXf' : (fun t => X t) =ᵐ[ν] f := hae.mono fun t ht => hXf t ht.1
  have hfb : ∀ᵐ t ∂ν, f t ∈ Icc 0 hi := hae.mono fun t ht => (hXf t ht.1) ▸ hb t ht
  have hint : Integrable f ν :=
    (integrable_const hi).mono hf.aestronglyMeasurable (hfb.mono fun t ht => by
      rw [Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (ht.1.trans ht.2)]
      exact ht.2)
  rw [integral_congr_ae hXf']
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · have hre := setIntegral_le_integral (s := ({1} : Set ℝ)) hint (hfb.mono fun t ht => ht.1)
    rw [integral_singleton, smul_eq_mul, ← hXf 1 zero_le_one] at hre
    have hν1 : a₀ ≤ ν.real {1} := by
      rw [measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _)).1 hatom
    refine le_trans ?_ hre
    calc
      a₀ * lo ≤ a₀ * X 1 := mul_le_mul_of_nonneg_left hlo ha₀
      _ ≤ ν.real {1} * X 1 := mul_le_mul_of_nonneg_right hν1 (hb 1 h1).1
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae hint (integrable_const hi) (hfb.mono fun t ht => ht.2)

/-- `a₀ ≤ c_ν ≤ 1`. -/
public theorem meanTime_bounds {ν : Measure ℝ} (hν : IsObservationLaw 1 ν) {a₀ : ℝ}
    (ha₀ : 0 ≤ a₀) (hatom : ENNReal.ofReal a₀ ≤ ν {1}) :
    a₀ ≤ Observation.meanTime ν ∧ Observation.meanTime ν ≤ 1 := by
  have h := law_average_bounds hν ha₀ hatom (X := fun t => t) measurable_id (fun _ _ => rfl)
    (lo := 1) (hi := 1) (fun t ht => ⟨ht.1, ht.2⟩) le_rfl
  rw [mul_one] at h
  exact h

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The point variance at ν is the ν-average of the per-time point integral over `b_ν`. -/
public theorem observation_pointVariance_eq (ν : Measure ℝ) (η : Mollifier) (d v : ℝ)
    (μ : Measure Height) (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) :
    Observation.pointVariance ν η d v μ P ξ =
      (Observation.pointVarianceNormalization ν η d l)⁻¹ *
        ∫ t, pointIntegral η d v μ P ξ t ∂ν := rfl

/-- The noise measurement at ν is the ν-average of the per-time cell integral over `c_ν`. -/
public theorem observation_measuredNoise_eq (ν : Measure ℝ) (η : Mollifier) (d v : ℝ)
    (μ : Measure Height) (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) :
    Observation.measuredNoise ν η d v μ P ξ =
      (Observation.meanTime ν)⁻¹ * ∫ t, cellIntegral η d v μ P ξ t ∂ν := by
  unfold Observation.measuredNoise cellIntegral
  rw [integral_const_mul]
  ring

end KPZ.Strong.MeasurementsProof
