module

public import KPZ.Defs.Measurements
import KPZ.Proofs.Common.CellTests
public import KPZ.Proofs.Sec10.LargeRadii.Covariance
import KPZ.Proofs.Foundations.Maps.Torus
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Bounds for the point value and the cell integral of a covariance envelope

The proof of paper 2, Proposition 7.10 (`paper-strong/sections/07-measurements.tex:601–618`) bounds
`V_R` by `κ_T(0)` and `Q_R` by the integral of `κ_T` over the torus, from the bounds of
Proposition 7.9 (`p.contrast`). This file does that for one covariance `f = κ_t(0, ·)` at one time;
`KPZ.LargeRadiiProof.covariance_integrals` does it for the β-average. The decay
integrals are copied from `Proofs/Sec10/LargeRadii/Covariance.lean`, where they are private.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace KPZ.Strong.MeasurementsProof

open KPZ.LargeRadiiProof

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

/-- Upper bounds for the value at the origin and for the cell integral of a nonnegative function
with a decay envelope of width `r`. -/
public theorem cell_upper {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {r b : ℝ} (hr : 0 < r)
    (hb : 0 ≤ b) {f : Plane → ℝ} (hm : Measurable f)
    (hu : ∀ z, 0 ≤ f z ∧ f z ≤ b * (1 + torusNorm l z / r) ^ (-(3 : ℝ))) :
    (0 ≤ f 0 ∧ f 0 ≤ b) ∧ IntegrableOn f (cell l) ∧
      0 ≤ (∫ z in cell l, f z) ∧ (∫ z in cell l, f z) ≤ b * (r ^ 2 * decayMass) := by
  have hzero : (0 : Plane) ∈ cell l := fun i => by simpa using hl
  have hz : torusNorm l (0 : Plane) = 0 :=
    (KPZ.torusNorm_eq_norm_on_cell hl hlt hzero).trans norm_zero
  have hdecay := (decay_integrable hr).const_mul b
  have hbound z (hz' : z ∈ cell l) : ‖f z‖ ≤ b * (1 + ‖z‖ / r) ^ (-(3 : ℝ)) := by
    rw [Real.norm_of_nonneg (hu z).1, ← KPZ.torusNorm_eq_norm_on_cell hl hlt hz']
    exact (hu z).2
  have hint : IntegrableOn f (cell l) :=
    hdecay.integrableOn.mono' hm.aestronglyMeasurable
      ((ae_restrict_mem (Maps.measurableSet_cell l)).mono fun z hz' => hbound z hz')
  refine ⟨⟨(hu 0).1, ?_⟩, hint, integral_nonneg_of_ae (ae_of_all _ fun z => (hu z).1), ?_⟩
  · simpa only [hz, zero_div, add_zero, Real.one_rpow, mul_one] using (hu 0).2
  · calc
      (∫ z in cell l, f z) ≤ ∫ z in cell l, b * (1 + ‖z‖ / r) ^ (-(3 : ℝ)) :=
        integral_mono_ae hint hdecay.integrableOn
          ((ae_restrict_mem (Maps.measurableSet_cell l)).mono fun z hz' =>
            (le_abs_self _).trans (hbound z hz'))
      _ ≤ ∫ z : Plane, b * (1 + ‖z‖ / r) ^ (-(3 : ℝ)) :=
        setIntegral_le_integral hdecay
          (ae_of_all _ fun _ => mul_nonneg hb (Real.rpow_nonneg (by positivity) _))
      _ = _ := by rw [integral_const_mul, decay_integral hr]

/-- Lower bound for the cell integral of a nonnegative integrable function that is at least `a`
on the disk of radius `c r`, if that disk fits in the cell. -/
public theorem cell_lower {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) {r c a : ℝ} (hr : 0 < r)
    (hc : 0 < c) (hfit : 2 * (c * r) ≤ l.toReal) {f : Plane → ℝ}
    (hint : IntegrableOn f (cell l)) (hnn : ∀ z, 0 ≤ f z)
    (ha : ∀ z : Plane, ‖z‖ ≤ c * r → a ≤ f z) :
    Real.pi * (c * r) ^ 2 * a ≤ ∫ z in cell l, f z := by
  have hsub : ball (0 : Plane) (c * r) ⊆ cell l := by
    intro z hz' i
    have hn : ‖z‖ < c * r := by simpa only [mem_ball, dist_zero_right] using hz'
    have hcoord := PiLp.norm_apply_le (p := 2) z i
    rw [Real.norm_eq_abs] at hcoord
    rw [← ENNReal.ofReal_toReal hlt.ne,
      ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hl.ne' hlt.ne)]
    linarith only [hcoord, hn, hfit]
  have hball : volume (ball (0 : Plane) (c * r)) =
      ENNReal.ofReal (Real.pi * (c * r) ^ 2) := by
    rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_mul Real.pi_nonneg,
      ENNReal.ofReal_pow (mul_pos hc hr).le]
    ring
  have hfball : IntegrableOn (fun _ : Plane => a) (ball 0 (c * r)) :=
    integrableOn_const (by rw [hball]; exact ENNReal.ofReal_ne_top)
  calc
    Real.pi * (c * r) ^ 2 * a = ∫ _ in ball (0 : Plane) (c * r), a := by
      rw [setIntegral_const, measureReal_def, hball, ENNReal.toReal_ofReal (by positivity),
        smul_eq_mul]
    _ ≤ ∫ z in ball (0 : Plane) (c * r), f z :=
      setIntegral_mono_on hfball (hint.mono_set hsub) measurableSet_ball
        (fun z hz' => ha z (by
          simpa only [mem_ball, dist_zero_right] using (show dist z 0 < c * r from hz').le))
    _ ≤ ∫ z in cell l, f z :=
      setIntegral_mono_set hint (ae_of_all _ fun z => hnn z) (ae_of_all _ hsub)

end KPZ.Strong.MeasurementsProof
