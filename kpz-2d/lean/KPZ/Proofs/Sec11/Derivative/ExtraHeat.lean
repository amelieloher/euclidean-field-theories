module

public import KPZ.Defs.Growth
public import KPZ.Defs.Heights
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup

/-! # The additional free heat unit in the displacement estimate

One can bound the two-unit smoothing of the starting shape directly from
the one-unit envelope, by a Gaussian exponential moment.
-/

open Filter MeasureTheory Set

namespace KPZ.DerivativeProof

open Foundations.HeightHeat

private theorem heat_exp_linear_le (L : ℝ) (z : Plane) :
    heatKernel 1 z * Real.exp (L * ‖z‖) ≤ 2 * Real.exp (L ^ 2) * heatKernel 2 z := by
  have he : Real.exp (-‖z‖ ^ 2 / (2 * 1)) * Real.exp (L * ‖z‖) ≤
      Real.exp (L ^ 2) * Real.exp (-‖z‖ ^ 2 / (2 * 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [sq_nonneg (‖z‖ / 2 - L)]
  unfold heatKernel
  calc
    _ = (2 * Real.pi * 1)⁻¹ *
        (Real.exp (-‖z‖ ^ 2 / (2 * 1)) * Real.exp (L * ‖z‖)) := by ring
    _ ≤ (2 * Real.pi * 1)⁻¹ *
        (Real.exp (L ^ 2) * Real.exp (-‖z‖ ^ 2 / (2 * 2))) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by field_simp [Real.pi_ne_zero]

/-- An upper envelope on the one-unit smoothed height implies an upper envelope on
the two-unit smoothed height with the same linear coefficient. -/
public theorem smoothedHeight_two_upper {h : Height} {C : ℝ} (hC : ∀ z, h z ≤ C)
    {b L : ℝ} (hL : 0 ≤ L) (hlin : ∀ z, smoothedHeight 1 h z ≤ b + L * ‖z‖) (x : Plane) :
    Real.exp (smoothedHeight 2 h x) ≤ 2 * Real.exp (b + L * ‖x‖ + L ^ 2) := by
  let g (z : Plane) := Real.exp (h z)
  have hg : Measurable g := h.continuous.measurable.exp
  have hb (z : Plane) : |g z| ≤ Real.exp C :=
    (abs_of_pos (Real.exp_pos _)).trans_le (Real.exp_le_exp.mpr (hC z))
  have hone (z : Plane) : heatAverage 1 g z = Real.exp (smoothedHeight 1 h z) := by
    unfold heatAverage smoothedHeight
    rw [Real.exp_log (average_pos one_pos h.continuous.measurable hC z)]
  have he : Real.exp (smoothedHeight 2 h x) = heatAverage 1 (heatAverage 1 g) x := by
    rw [heatAverage_comp hg hb one_pos one_pos, one_add_one_eq_two]
    unfold heatAverage smoothedHeight
    rw [Real.exp_log (average_pos two_pos h.continuous.measurable hC x)]
  have hB (z : Plane) : |heatAverage 1 g z| ≤ Real.exp C := by
    rw [hone, abs_of_pos (Real.exp_pos _)]
    rw [← hone]
    exact (heatAverage_bounds one_pos hg (fun w => (Real.exp_pos (h w)).le)
      (fun w => Real.exp_le_exp.mpr (hC w)) z).2
  rw [he, heatAverage]
  calc
    _ ≤ ∫ z, (2 * Real.exp (b + L * ‖x‖ + L ^ 2)) * heatKernel 2 (x - z) := by
      refine integral_mono (heatAverage_integrable
        (measurable_heatAverage 1 hg) hB one_pos x) ((kernel_integrable two_pos x).const_mul _) ?_
      intro z
      have hn : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
        simpa only [sub_sub_cancel, add_comm ‖x‖] using norm_sub_le x (x - z)
      have hh := (hlin z).trans (add_le_add_right (mul_le_mul_of_nonneg_left hn hL) b)
      calc
        _ ≤ heatKernel 1 (x - z) * Real.exp (b + L * (‖x‖ + ‖x - z‖)) := by
          dsimp only
          rw [hone]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (kernel_pos one_pos _).le
        _ = Real.exp (b + L * ‖x‖) * (heatKernel 1 (x - z) * Real.exp (L * ‖x - z‖)) := by
          rw [mul_add, ← add_assoc, Real.exp_add]
          ring
        _ ≤ Real.exp (b + L * ‖x‖) * (2 * Real.exp (L ^ 2) * heatKernel 2 (x - z)) :=
          mul_le_mul_of_nonneg_left (heat_exp_linear_le L (x - z)) (Real.exp_pos _).le
        _ = _ := by rw [Real.exp_add (b + L * ‖x‖) (L ^ 2)]; ring
    _ = _ := by rw [integral_const_mul, kernel_mass two_pos x, mul_one]

end KPZ.DerivativeProof
