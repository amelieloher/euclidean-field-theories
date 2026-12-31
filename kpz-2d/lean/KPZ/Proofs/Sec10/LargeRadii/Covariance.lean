module

import KPZ.Proofs.Common.CellTests
public import KPZ.Statements.Sec10.MeasurementReduction
import KPZ.Proofs.Sec10.MeasurementReduction.ObservationTimeLaw
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The spatial decay and observation-time atom in the proof of Proposition 10.9. -/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace KPZ.LargeRadiiProof

@[expose] public noncomputable def decayMass : ℝ :=
  ∫ z : Plane, (1 + ‖z‖) ^ (-(3 : ℝ))

private theorem decay_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (fun z : Plane => (1 + ‖z‖ / r) ^ (-(3 : ℝ))) := by
  have h : Integrable (fun z : Plane => (1 + ‖z‖) ^ (-(3 : ℝ))) :=
    integrable_one_add_norm (by norm_num : (Module.finrank ℝ Plane : ℝ) < 3)
  convert (integrable_comp_smul_iff volume (fun z : Plane => (1 + ‖z‖) ^ (-(3 : ℝ)))
    (inv_ne_zero hr.ne')).2 h using 1
  ext z
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), div_eq_inv_mul]

private theorem decay_integral {r : ℝ} (hr : 0 < r) :
    (∫ z : Plane, (1 + ‖z‖ / r) ^ (-(3 : ℝ))) = r ^ 2 * decayMass := by
  have he (z : Plane) : (1 + ‖z‖ / r) ^ (-(3 : ℝ)) = (1 + ‖r⁻¹ • z‖) ^ (-(3 : ℝ)) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), div_eq_inv_mul]
  simp_rw [he]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun z : Plane => (1 + ‖z‖) ^ (-(3 : ℝ)))
    r⁻¹ (hR := inv_nonneg.mpr hr.le), finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul]
  rfl

private theorem time_bounds {f : ℝ → ℝ} {a b : ℝ} (hi : Integrable f observationTimeLaw)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t ∧ f t ≤ b) (ha : a ≤ f 1) :
    Real.exp (-1) * a ≤ (∫ t, f t ∂observationTimeLaw) ∧
      (∫ t, f t ∂observationTimeLaw) ≤ b := by
  obtain ⟨hprob, hs, hatom, _, _⟩ := Foundations.observationTimeLawFacts
  let := hprob
  have hmem : ∀ᵐ t ∂observationTimeLaw, t ∈ Icc (0 : ℝ) 1 := ae_iff.mpr hs
  constructor
  · have hre := setIntegral_le_integral (s := ({1} : Set ℝ)) hi
      (hmem.mono fun t ht => (hf t ht).1)
    rw [integral_singleton, measureReal_def, hatom,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] at hre
    exact (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans hre
  · simpa only [integral_const, probReal_univ, one_smul] using
      (integral_mono_ae hi (integrable_const b) (hmem.mono fun t ht => (hf t ht).2))

public theorem covariance_integrals {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {r c a b : ℝ} (hr : 0 < r) (hc : 0 < c) (hfit : 2 * (c * r) ≤ l.toReal)
    (hb : 0 ≤ b) {κ : ℝ → Plane → ℝ} (hm : Measurable (Function.uncurry κ))
    (hi₀ : Integrable (fun t => κ t 0) observationTimeLaw)
    (hi : Integrable (Function.uncurry κ) (observationTimeLaw.prod (volume.restrict (cell l))))
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, 0 ≤ κ t z ∧
      κ t z ≤ b * (1 + torusNorm l z / r) ^ (-(3 : ℝ)))
    (ha : ∀ z : Plane, ‖z‖ ≤ c * r → a ≤ κ 1 z) :
    (Real.exp (-1) * a ≤ (∫ t, κ t 0 ∂observationTimeLaw) ∧
      (∫ t, κ t 0 ∂observationTimeLaw) ≤ b) ∧
    (Real.exp (-1) * (Real.pi * (c * r) ^ 2 * a) ≤
        (∫ t, (∫ z in cell l, κ t z) ∂observationTimeLaw) ∧
      (∫ t, (∫ z in cell l, κ t z) ∂observationTimeLaw) ≤ b * (r ^ 2 * decayMass)) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hzero : (0 : Plane) ∈ cell l := fun i => by simpa using hl
  have hz : torusNorm l (0 : Plane) = 0 :=
    (KPZ.torusNorm_eq_norm_on_cell hl hlt hzero).trans norm_zero
  have hdecay := (decay_integrable hr).const_mul b
  have hbound t (ht : t ∈ Icc (0 : ℝ) 1) z (hz' : z ∈ cell l) :
      ‖κ t z‖ ≤ b * (1 + ‖z‖ / r) ^ (-(3 : ℝ)) := by
    rw [Real.norm_of_nonneg (hu t ht z).1, ← KPZ.torusNorm_eq_norm_on_cell hl hlt hz']
    exact (hu t ht z).2
  have hint t (ht : t ∈ Icc (0 : ℝ) 1) : IntegrableOn (κ t) (cell l) :=
    hdecay.integrableOn.mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      ((ae_restrict_mem (Maps.measurableSet_cell l)).mono fun z hz' => hbound t ht z hz')
  refine ⟨time_bounds hi₀ (fun t ht => ⟨(hu t ht 0).1, ?_⟩) (ha 0 (by simpa using (mul_pos hc hr).le)), ?_⟩
  · simpa only [hz, zero_div, add_zero, Real.one_rpow, mul_one] using (hu t ht 0).2
  · apply time_bounds hi.integral_prod_left
    · intro t ht
      refine ⟨integral_nonneg (fun z => (hu t ht z).1), ?_⟩
      calc
        (∫ z in cell l, κ t z) ≤ ∫ z in cell l, b * (1 + ‖z‖ / r) ^ (-(3 : ℝ)) :=
          integral_mono_ae (hint t ht) hdecay.integrableOn
            ((ae_restrict_mem (Maps.measurableSet_cell l)).mono fun z hz' =>
              (le_abs_self _).trans (hbound t ht z hz'))
        _ ≤ ∫ z : Plane, b * (1 + ‖z‖ / r) ^ (-(3 : ℝ)) :=
          setIntegral_le_integral hdecay (ae_of_all _ fun _ => mul_nonneg hb (Real.rpow_nonneg (by positivity) _))
        _ = _ := by rw [integral_const_mul, decay_integral hr]
    · have hsub : ball (0 : Plane) (c * r) ⊆ cell l := by
        intro z hz' i
        have hn : ‖z‖ < c * r := by simpa only [mem_ball, dist_zero_right] using hz'
        have hcoord := PiLp.norm_apply_le (p := 2) z i
        rw [Real.norm_eq_abs] at hcoord
        rw [← ENNReal.ofReal_toReal hlt.ne, ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hl.ne' hlt.ne)]
        linarith only [hcoord, hn, hfit]
      have hball : volume (ball (0 : Plane) (c * r)) =
          ENNReal.ofReal (Real.pi * (c * r) ^ 2) := by
        rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_mul Real.pi_nonneg, ENNReal.ofReal_pow (mul_pos hc hr).le]
        ring
      have hfball : IntegrableOn (fun _ : Plane => a) (ball 0 (c * r)) :=
        integrableOn_const (by rw [hball]; exact ENNReal.ofReal_ne_top)
      calc
        Real.pi * (c * r) ^ 2 * a = ∫ _ in ball (0 : Plane) (c * r), a := by
          rw [setIntegral_const, measureReal_def, hball, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        _ ≤ ∫ z in ball (0 : Plane) (c * r), κ 1 z :=
          setIntegral_mono_on hfball ((hint 1 h1).mono_set hsub) measurableSet_ball
            (fun z hz' => ha z (by simpa only [mem_ball, dist_zero_right] using (show dist z 0 < c * r from hz').le))
        _ ≤ ∫ z in cell l, κ 1 z :=
          setIntegral_mono_set (hint 1 h1) (ae_of_all _ fun z => (hu 1 h1 z).1)
            (ae_of_all _ hsub)

end KPZ.LargeRadiiProof
