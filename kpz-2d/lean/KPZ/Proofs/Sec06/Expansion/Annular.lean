module

public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec05.ContactSquare.PeriodicPotential
import KPZ.Proofs.Sec08.Resolvent.Mollifier

/-! Locally the annular profiles in two large periods are equal
(Step 4 of the proof of Theorem 6.4). -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Expansion

private theorem circleVector_norm (θ : ℝ) : ‖(!₂[Real.cos θ, Real.sin θ] : Plane)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [add_comm, Real.sin_sq_add_cos_sq, Real.sqrt_one]

/-- The unperiodised circular profile has support in the disk of radius `9/8`. -/
public theorem circleProfile_support (η : Mollifier) {x : Plane} (hx : 9/8 < ‖x‖) :
    circleProfile η x = 0 := by
  have he (θ : ℝ) : rescale (1/2) η.autocorr (x - !₂[Real.cos θ, Real.sin θ]) = 0 := by
    let y : Plane := !₂[Real.cos θ, Real.sin θ]
    have h := norm_add_le (x-y) y
    rw [sub_add_cancel, show ‖y‖ = 1 from circleVector_norm θ] at h
    exact resolvent_rescale_autocorr_vanishes η (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith only [hx,h])
  simp only [circleProfile, he, intervalIntegral.integral_zero, mul_zero]

public theorem annularProfile_support (η : Mollifier) {D : ℝ} (hD : 0 < D) {x : Plane}
    (hx : 9 * D / 8 < ‖x‖) : rescale D (circleProfile η) x = 0 := by
  have h : 9/8 < ‖D⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD.le), ← div_eq_inv_mul, lt_div_iff₀ hD]
    convert hx using 1
    ring
  simp only [rescale, circleProfile_support η h, mul_zero]

/-- Inside the central window all annular multipliers are independent of both
the cutoff and the period. -/
public theorem annularProfile_local (η : Mollifier) {l : ℝ≥0∞}
    (hl : 1 ≤ l.toReal) {d D : ℝ} (hD : 0 < D) (hD₁ : D ≤ 1/8)
    (hd : 2*d ≤ D) {x : Plane} (hx : ‖x‖ ≤ l.toReal / 2) :
    periodize l (trialProfile η d D) x = rescale D (circleProfile η) x := by
  rw [trialProfile, ite_eq_left hd]
  apply ContactSquare.periodize_eq_of_short_support (R := 9 * D / 8)
    (fun y hy => annularProfile_support η hD hy)
  linarith only [hl,hD₁,hx]

end KPZ.Expansion
