module

public import KPZ.Defs.Plane
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The deterministic Laplace estimates for a disk

The Gaussian insertion has a fixed-volume lower bound after multiplying by
the Jacobian. The far part of every tested integral has a Gaussian upper bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

/-- On the ball of inverse rescaling radius the Gaussian insertion is bounded
below by its value at physical distance one. -/
public theorem gaussian_laplace_lower {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (x : Plane) (f : Plane → ℝ) {m : ℝ}
    (hf : ∀ z ∈ Metric.ball x R⁻¹, m ≤ f z) :
    ENNReal.ofReal (Real.pi * Real.exp (-1 / 2) * Real.exp (A * m)) ≤
      ENNReal.ofReal (R ^ 2) *
        ∫⁻ z : Plane, ENNReal.ofReal (Real.exp (-(‖R • z - R • x‖ ^ 2) / 2)) *
          ENNReal.ofReal (Real.exp (A * f z)) := by
  let c := ENNReal.ofReal (Real.exp (-1 / 2)) * ENNReal.ofReal (Real.exp (A * m))
  let g (z : Plane) := ENNReal.ofReal (Real.exp (-(‖R • z - R • x‖ ^ 2) / 2)) *
    ENNReal.ofReal (Real.exp (A * f z))
  have hW (z : Plane) (hz : z ∈ Metric.ball x R⁻¹) : c ≤ g z := by
    have hz' : ‖R • z - R • x‖ ≤ 1 := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
      have h := mul_le_mul_of_nonneg_left (show ‖z - x‖ ≤ R⁻¹ from
        (by simpa only [Metric.mem_ball, dist_eq_norm] using hz : ‖z - x‖ < R⁻¹).le) hR.le
      rwa [mul_inv_cancel₀ hR.ne'] at h
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hz' 2
    exact mul_le_mul'
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hsq])))
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hf z hz) hA)))
  have hvol : ENNReal.ofReal (R ^ 2) * volume (Metric.ball x R⁻¹) = ENNReal.ofReal Real.pi := by
    rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (inv_nonneg.mpr hR.le),
      ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
      ← mul_pow, mul_inv_cancel₀ hR.ne', one_pow, ENNReal.ofReal_one, one_mul]
  calc
    _ = ENNReal.ofReal Real.pi * c := by
      dsimp [c]
      rw [ENNReal.ofReal_mul (mul_nonneg Real.pi_pos.le (Real.exp_pos _).le),
        ENNReal.ofReal_mul Real.pi_pos.le, mul_assoc]
    _ = ENNReal.ofReal (R ^ 2) * (∫⁻ _ in Metric.ball x R⁻¹, c) := by
      simp only [setLIntegral_const]
      calc
        ENNReal.ofReal Real.pi * c = (ENNReal.ofReal (R ^ 2) * volume (Metric.ball x R⁻¹)) * c :=
          congrArg (· * c) hvol.symm
        _ = _ := by ac_rfl
    _ ≤ ENNReal.ofReal (R ^ 2) * (∫⁻ z in Metric.ball x R⁻¹, g z) := by
      exact mul_le_mul' le_rfl (setLIntegral_mono' Metric.isOpen_ball.measurableSet hW)
    _ ≤ _ := by
      exact mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)

/-- A parabolic upper envelope makes the far integral exponentially small.
The integral factor is the finite Gaussian integral at a fixed coefficient. -/
public theorem laplace_far_upper {A c R : ℝ} (hA : 1 ≤ A) (hc : 0 < c) (hR : 0 ≤ R)
    {V : ℝ} {f : Plane → ℝ} (hf : ∀ x, f x ≤ V - c * ‖x‖ ^ 2) :
    (∫⁻ x in {x : Plane | R ≤ ‖x‖}, ENNReal.ofReal (Real.exp (A * f x))) ≤
      ENNReal.ofReal (Real.exp (A * (V - c * R ^ 2 / 2))) *
        ENNReal.ofReal (∫ x : Plane, Real.exp (-(c / 2) * ‖x‖ ^ 2)) := by
  let U := {x : Plane | R ≤ ‖x‖}
  let g (x : Plane) := ENNReal.ofReal (Real.exp (-(c / 2) * ‖x‖ ^ 2))
  let b := ENNReal.ofReal (Real.exp (A * (V - c * R ^ 2 / 2)))
  have hU : MeasurableSet U := (isClosed_le continuous_const continuous_norm).measurableSet
  have hg : Measurable g := by unfold g; fun_prop
  have ha : 0 ≤ A := zero_le_one.trans hA
  calc
    _ ≤ ∫⁻ x in U, b * g x := by
      refine setLIntegral_mono' hU fun x hx => ?_
      dsimp [b, g]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left (hf x) ha
      have hsq : R ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hR hx 2
      have he₁ := mul_le_mul_of_nonneg_left hsq (show 0 ≤ A * c by positivity)
      have he₂ := mul_le_mul_of_nonneg_right hA (show 0 ≤ c * ‖x‖ ^ 2 by positivity)
      linarith only [hh, he₁, he₂]
    _ ≤ ∫⁻ x, b * g x := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_const_mul _ hg]
      congr 1
      exact (ofReal_integral_eq_lintegral_ofReal
        (Foundations.HeightHeat.integrable_gaussian (by positivity : 0 < c / 2))
        (ae_of_all _ fun x => (Real.exp_pos _).le)).symm

end KPZ.DerivativeProof
