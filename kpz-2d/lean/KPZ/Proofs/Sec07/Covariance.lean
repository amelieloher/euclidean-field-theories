module

import KPZ.Proofs.Common.ObservationTime
public import KPZ.Statements.Sec07.OrnsteinUhlenbeck
public import KPZ.Statements.Foundations.LinearField
import KPZ.Proofs.Sec07.Covariance.Estimate
import KPZ.Proofs.Sec07.Covariance.FieldMoments
import Mathlib.Probability.Moments.Variance

/-! Lemma 7.3, the bounds and covariance of the linear directional test. -/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KPZ

public theorem directionalLinearCovariance_partBounds_of :
    DirectionalLinearCovariance.partBounds.Stmt := by
  intro η ψ
  obtain ⟨b, hb, hlow⟩ := Covariance.covariance_lower η ψ
  obtain ⟨A, _, hupp⟩ := Covariance.covariance_estimates η ψ
  let C := max b⁻¹ (A + 1)
  have hC : 0 < C := (inv_pos.mpr hb).trans_le (le_max_left _ _)
  have hCA : A ≤ C := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  have hCb : C⁻¹ ≤ b := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hb) (le_max_left b⁻¹ (A + 1))
  refine ⟨C, hC, fun d hd l hl hlt => ?_⟩
  refine ⟨Covariance.covariance_strictAnti η ψ hd.1.le hd.2 hl hlt,
    Covariance.covariance_contDiffOn η ψ d hl hlt, Covariance.planeCovariance_contDiffOn η ψ,
    hCb.trans (hlow d hd l hl hlt).1, fun s hs => hCb.trans ((hlow d hd l hl hlt).2 s hs),
    fun s hs j hj => ?_⟩
  have h := hupp d l hl hlt s hs j hj
  exact ⟨h.1.trans hCA, h.2.trans (mul_le_mul_of_nonneg_right hCA (by positivity))⟩

private theorem observationLaw_finite : IsFiniteMeasure observationTimeLaw := by
  constructor
  rw [observationTimeLaw, Measure.add_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _)]
  have he : (∫⁻ t, ENNReal.ofReal (Real.exp (-t)) ∂volume.restrict (Ioo 0 1)) < ⊤ := by
    have ha : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 1), ENNReal.ofReal (Real.exp (-t)) ≤ 1 := by
      exact (ae_restrict_iff' measurableSet_Ioo).2 <| Eventually.of_forall fun t ht => by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le))
    calc
      _ ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂volume.restrict (Ioo 0 1) := lintegral_mono_ae ha
      _ < ⊤ := by simp [Measure.restrict_apply, Real.volume_Ioo]
  exact ENNReal.add_lt_top.mpr ⟨he, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)⟩

public theorem directionalLinearCovariance_partField_of
    (h1 : Foundations.StationaryHeatFourierModes.Stmt) :
    DirectionalLinearCovariance.partField.Stmt := by
  intro η ψ Ω _ P _ l ξ hξ hl hlt d hd v N hv hN F
  let U := Covariance.unitDirectionalTest η ψ d N ξ
  let C := directionalCovariance η ψ d l
  obtain ⟨hU, hUU⟩ := Covariance.unitDirectionalTest_moments h1 η ψ Ω P hξ hl hlt hd hN
  have hF (t : ℝ) : MemLp (F t) 2 P := (hU t).1.const_mul (Real.sqrt v)
  have hcenter (t : ℝ) : ∫ ω, F t ω ∂P = 0 := by
    change (∫ ω, Real.sqrt v * U t ω ∂P) = 0
    rw [integral_const_mul, (hU t).2, mul_zero]
  have hprod (t r : ℝ) : (∫ ω, F t ω * F r ω ∂P) = (v / N) * C (N * |t-r|) := by
    have he (ω : Ω) : F t ω * F r ω = v * (U t ω * U r ω) := by
      change (Real.sqrt v * U t ω) * (Real.sqrt v * U r ω) = _
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hv.le]
    simp_rw [he]
    rw [integral_const_mul, hUU]
    unfold C
    ring
  have hcov (t r : ℝ) : covariance (F t) (F r) P = (v / N) * C (N * |t-r|) := by
    rw [covariance_eq_sub (hF t) (hF r)]
    change (∫ ω, F t ω * F r ω ∂P) - (∫ ω, F t ω ∂P) * (∫ ω, F r ω ∂P) = _
    rw [hcenter, zero_mul, sub_zero, hprod]
  refine ⟨hF, hcov, fun t => ?_, ?_⟩
  · rw [← covariance_self (hF t).aemeasurable, hcov]
    simp only [sub_self, abs_zero, mul_zero, C]
  · intro τ hτ energy
    have henergy (t : ℝ) : energy t = (v / N) * (C 0 - C (N * |t|)) := by
      change (∫ ω, F 0 ω * (F 0 ω - F t ω) ∂P) = _
      simp_rw [mul_sub]
      have hi (r : ℝ) : Integrable (fun ω => F 0 ω * F r ω) P :=
        (hF 0).integrable_mul (hF r)
      rw [integral_sub (hi 0) (hi t), hprod, hprod]
      simp only [sub_self, abs_zero, mul_zero, zero_sub, abs_neg]
    let β := scaledObservationTimeLaw τ
    let : IsFiniteMeasure observationTimeLaw := observationLaw_finite
    let : IsFiniteMeasure β := by unfold β scaledObservationTimeLaw; infer_instance
    have hβ : ∀ᵐ t ∂β, t ∈ Icc 0 τ := KPZ.scaledObservationTimeLaw_ae_mem hτ.1.le
    let g (t : ℝ) := (v / N) * (C 0 - C (N * t))
    have hg : ContinuousOn g (Icc 0 τ) := by
      have hC := (Covariance.covariance_contDiffOn η ψ d hl hlt).continuousOn
      have hr : Continuous (fun t : ℝ => N * t) := continuous_const.mul continuous_id
      exact (continuousOn_const.sub (hC.comp hr.continuousOn
        (fun t ht => mul_nonneg hN.le ht.1))).const_mul _
    have hi : Integrable g β := by
      rw [← Measure.restrict_eq_self_of_ae_mem hβ]
      exact hg.integrableOn_compact isCompact_Icc
    have heq : energy =ᵐ[β] g := by
      filter_upwards [hβ] with t ht
      rw [henergy, abs_of_nonneg ht.1]
    refine ⟨hi.congr heq.symm, ?_⟩
    change 2 * (∫ t, energy t ∂β) = _
    rw [integral_congr_ae heq, linearDirectionalEnergy]
    simp only [g, integral_const_mul, β, C]
    ring

end KPZ
