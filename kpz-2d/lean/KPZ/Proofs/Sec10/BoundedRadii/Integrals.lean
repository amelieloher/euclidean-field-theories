module

import KPZ.Proofs.Common.CellTests
public import KPZ.Defs.Measurements
import KPZ.Proofs.Sec10.BoundedRadii.Geometry
import KPZ.Proofs.Sec10.MeasurementReduction.ObservationTimeLaw
import KPZ.Proofs.Sec07.Covariance.Lattice
import KPZ.Proofs.Foundations.Maps.Torus

/-! Bounds for the measurement integrals from a covariance envelope and the atom at one. -/

open Filter MeasureTheory ProbabilityTheory Set Metric
open KPZ.Foundations
open scoped ENNReal

namespace KPZ.BoundedRadiiProof

private theorem time_integral_bounds {f : ℝ → ℝ} (hf : Integrable f observationTimeLaw)
    {m M : ℝ} (hm : m ≤ f 1) (h : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ M) :
    (∫ t, f t ∂observationTimeLaw) ∈ Icc (Real.exp (-1) * m) M := by
  obtain ⟨hprob, hsupp, hatom, _, _⟩ := Foundations.observationTimeLawFacts
  let := hprob
  have hae : ∀ᵐ t ∂observationTimeLaw, t ∈ Icc (0 : ℝ) 1 := ae_iff.2 hsupp
  refine ⟨?_, ?_⟩
  · have hh := setIntegral_le_integral (s := ({1} : Set ℝ)) hf (hae.mono fun t ht => (h t ht).1)
    rw [integral_singleton, Measure.real, hatom, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      smul_eq_mul] at hh
    exact (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans hh
  · exact (integral_mono_ae hf (integrable_const M) (hae.mono fun t ht => (h t ht).2)).trans_eq (by simp)

private theorem decay_le_envelope {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : 1 ≤ R)
    (z : Plane) :
    (1 + ‖z‖ / r) ^ (-(3 : ℝ)) ≤ R ^ 3 * Covariance.planeEnvelope z := by
  have hRp := zero_lt_one.trans_le hR
  have h : (1 + ‖z‖) / R ≤ 1 + ‖z‖ / r := by
    rw [add_div]
    exact add_le_add ((div_le_iff₀ hRp).2 (by simpa using hR))
      (div_le_div_of_nonneg_left (norm_nonneg _) hr hrR)
  have he := Real.rpow_le_rpow_of_nonpos (show 0 < (1 + ‖z‖) / R by positivity) h
    (by norm_num : -(3 : ℝ) ≤ 0)
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)] at he
  rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast] at he
  rw [div_pow, inv_div] at he
  rw [Real.rpow_neg (by positivity), show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  simpa only [Covariance.planeEnvelope, div_eq_mul_inv] using he

/-- Uniform two-sided bounds for the point and spatial covariance integrals in (10.20). -/
public theorem covariance_integral_bounds (U R m : ℝ) (hU : 0 < U) (hR : 1 ≤ R) (hm : 0 < m) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {l : ℝ≥0∞}, l < ⊤ → 8 ≤ l.toReal →
    ∀ r ∈ Icc 1 R, ∀ κ : ℝ → Plane → ℝ,
      Measurable (Function.uncurry κ) →
      Integrable (fun t => κ t 0) observationTimeLaw →
      Integrable (Function.uncurry κ) (observationTimeLaw.prod (volume.restrict (cell l))) →
      (∀ t ∈ Icc 0 1, ∀ z, 0 ≤ κ t z ∧ κ t z ≤ U * (1 + torusNorm l z / r) ^ (-(3 : ℝ))) →
      m ≤ κ 1 0 → (∀ z, κ 1 0 - κ 1 z ≤ U * ‖z‖ ^ 2) →
      (∫ t, κ t 0 ∂observationTimeLaw) ∈ Icc c C ∧
      (∫ t, (∫ z in cell l, κ t z) ∂observationTimeLaw) ∈ Icc c C := by
  let ρ := min 1 (m / (2 * U))
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  have hρ₁ : ρ ≤ 1 := min_le_left ..
  let V := (volume : Measure Plane).real (ball 0 ρ)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ hρ).ne'
    (measure_ball_lt_top.ne)
  let c := Real.exp (-1) * min m (V * (m / 2))
  let C := U + U * R ^ 3 * ∫ z, Covariance.planeEnvelope z
  have hC : U ≤ C := le_add_of_nonneg_right
    (mul_nonneg (by positivity) (integral_nonneg Covariance.planeEnvelope_nonneg))
  refine ⟨c, C, by positivity, hU.trans_le hC, ?_⟩
  intro l hlt hl r hr κ hκ hi₀ hi h hdiag hinc
  have hl₀ : 0 < l := ENNReal.toReal_pos_iff.mp
    (show 0 < l.toReal by linarith only [hl]) |>.1
  have hr₀ := zero_lt_one.trans_le hr.1
  have hκ₀ (t : ℝ) (ht : t ∈ Icc 0 1) : 0 ≤ κ t 0 ∧ κ t 0 ≤ U := by
    have hzero : torusNorm l 0 = 0 := by
      rw [KPZ.torusNorm_eq_norm_on_cell hl₀ hlt
        (ball_subset_cell hlt (by linarith only [hl] : 2 * 1 < l.toReal)
          (mem_ball_self one_pos)), norm_zero]
    simpa only [hzero, zero_div, add_zero, Real.one_rpow, mul_one] using h t ht 0
  have htime := time_integral_bounds hi₀ hdiag hκ₀
  refine ⟨⟨(mul_le_mul_of_nonneg_left (min_le_left ..) (Real.exp_pos _).le).trans htime.1,
    htime.2.trans hC⟩, ?_⟩
  let f (t : ℝ) := ∫ z in cell l, κ t z
  let g (z : Plane) := (U * R ^ 3) * Covariance.planeEnvelope z
  have hg : Integrable g := Covariance.planeEnvelope_integrable.const_mul _
  have hbound (t : ℝ) (ht : t ∈ Icc 0 1) {z : Plane} (hz : z ∈ cell l) :
      0 ≤ κ t z ∧ κ t z ≤ g z := by
    obtain ⟨hn, hu⟩ := h t ht z
    rw [KPZ.torusNorm_eq_norm_on_cell hl₀ hlt hz] at hu
    exact ⟨hn, hu.trans (by
      simpa only [g, mul_assoc] using mul_le_mul_of_nonneg_left
        (decay_le_envelope hr₀ hr.2 hR z) hU.le)⟩
  have hiκ (t : ℝ) (ht : t ∈ Icc 0 1) : IntegrableOn (κ t) (cell l) := by
    apply hg.integrableOn.mono' (hκ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (Maps.measurableSet_cell l)] with z hz
    change ‖κ t z‖ ≤ g z
    rw [Real.norm_of_nonneg (hbound t ht hz).1]
    exact (hbound t ht hz).2
  have hf (t : ℝ) (ht : t ∈ Icc 0 1) : 0 ≤ f t ∧ f t ≤ ∫ z, g z := by
    have hae := ae_restrict_mem (μ := (volume : Measure Plane)) (Maps.measurableSet_cell l)
    exact ⟨integral_nonneg_of_ae (hae.mono fun z hz => (hbound t ht hz).1),
      (integral_mono_ae (hiκ t ht) hg.integrableOn (hae.mono fun z hz => (hbound t ht hz).2)).trans
        (setIntegral_le_integral hg (Eventually.of_forall fun z =>
          mul_nonneg (by positivity) (Covariance.planeEnvelope_nonneg z)))⟩
  have ht1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hsub : ball (0 : Plane) ρ ⊆ cell l :=
    ball_subset_cell hlt (by linarith only [hρ₁, hl])
  have hdisk (z : Plane) (hz : z ∈ ball (0 : Plane) ρ) : m / 2 ≤ κ 1 z := by
    have hn : ‖z‖ ≤ ρ := (mem_ball_zero_iff.mp hz).le
    have hn₂ : ‖z‖ ^ 2 ≤ ρ :=
      (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (by
        rw [sq]
        exact mul_le_of_le_one_right hρ.le hρ₁)
    have hh := (le_div_iff₀ (show 0 < 2 * U by positivity)).mp
      (min_le_right 1 (m / (2 * U)))
    have hh' := mul_le_mul_of_nonneg_left hn₂ hU.le
    linarith only [hh, hh', hdiag, hinc z]
  let : IsFiniteMeasure ((volume : Measure Plane).restrict (ball 0 ρ)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hfone : V * (m / 2) ≤ f 1 := by
    have hi₁ := hiκ 1 ht1
    calc
      _ = ∫ _ in ball (0 : Plane) ρ, m / 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ z in ball (0 : Plane) ρ, κ 1 z :=
        integral_mono_ae (integrable_const _) (hi₁.mono_set hsub)
          ((ae_restrict_mem measurableSet_ball).mono hdisk)
      _ ≤ f 1 := setIntegral_mono_set hi₁
        ((ae_restrict_mem (Maps.measurableSet_cell l)).mono fun z hz => (hbound 1 ht1 hz).1)
        (Eventually.of_forall hsub)
  have hspace := time_integral_bounds hi.integral_prod_left hfone hf
  refine ⟨(mul_le_mul_of_nonneg_left (min_le_right ..) (Real.exp_pos _).le).trans hspace.1,
    hspace.2.trans ?_⟩
  rw [show (∫ z, g z) = U * R ^ 3 * ∫ z, Covariance.planeEnvelope z by
    exact integral_const_mul _ _]
  exact le_add_of_nonneg_left hU.le

end KPZ.BoundedRadiiProof
