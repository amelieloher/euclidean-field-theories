module

public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable

/-!
# Changing the smoothing time in the spatial tail bound

The planar lifts satisfy the Gaussian comparison directly.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Comparison

/-- The nonnegative logarithmic loss when comparing smoothing times s and 2s. -/
@[expose] public noncomputable def logLoss (s : ℝ) (h : Height) : ℝ :=
  Real.log 2 + smoothedHeight (2 * s) h 0 - smoothedHeight s h 0

public theorem measurable_logLoss (s : ℝ) : Measurable (logLoss s) := by
  have hm (r : ℝ) : Measurable (fun h : Height => smoothedHeight r h 0) := by
    change Measurable ((fun p : (ℝ × Height) × Plane => smoothedHeight p.1.1 p.1.2 p.2) ∘
      fun h => ((r, h), 0))
    exact Foundations.maximiserMeasurable.1.comp
      ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  exact (measurable_const.add (hm _)).sub (hm _)

private theorem kernel_double {s : ℝ} (hs : 0 < s) (x : Plane) :
    heatKernel s x = 2 * Real.exp (-‖x‖ ^ 2 / (4 * s)) * heatKernel (2 * s) x := by
  have he : -‖x‖ ^ 2 / (2 * s) = -‖x‖ ^ 2 / (4 * s) + -‖x‖ ^ 2 / (2 * (2 * s)) := by
    ring
  unfold heatKernel
  conv_lhs => rw [he, Real.exp_add]
  have hc : (2 * Real.pi * s)⁻¹ = 2 * (2 * Real.pi * (2 * s))⁻¹ := by
    field_simp [Real.pi_ne_zero, hs.ne']
  rw [hc]
  ring

/-- The density of the lifted maximiser at s relative to its density at 2s. -/
public theorem density_double {s : ℝ} (hs : 0 < s) (h : Height) (x : Plane) :
    heatKernel s (0 - x) * Real.exp (h x - smoothedHeight s h 0) =
      Real.exp (logLoss s h - ‖x‖ ^ 2 / (4 * s)) *
        (heatKernel (2 * s) (0 - x) * Real.exp (h x - smoothedHeight (2 * s) h 0)) := by
  rw [kernel_double hs, zero_sub, norm_neg, logLoss]
  have he : Real.log 2 + smoothedHeight (2 * s) h 0 - smoothedHeight s h 0 -
      ‖x‖ ^ 2 / (4 * s) + (h x - smoothedHeight (2 * s) h 0) =
      Real.log 2 + -‖x‖ ^ 2 / (4 * s) + (h x - smoothedHeight s h 0) := by ring
  calc
    _ = heatKernel (2 * s) (-x) *
        (Real.exp (Real.log 2) * Real.exp (-‖x‖ ^ 2 / (4 * s)) *
          Real.exp (h x - smoothedHeight s h 0)) := by rw [Real.exp_log (by norm_num)]; ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← he, Real.exp_add]
      ring

public theorem logLoss_nonneg {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) {h : Height} (hh : IsPeriodic l h) : 0 ≤ logLoss s h := by
  obtain ⟨B,hB⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh
  have hB' (z : Plane) := (le_abs_self (h z)).trans (hB z)
  have hs₂ : 0 < 2 * s := by positivity
  have hi := Foundations.HeightHeat.average_integrable hs h.continuous.measurable hB' 0
  have hi₂ := Foundations.HeightHeat.average_integrable hs₂ h.continuous.measurable hB' 0
  have hp := Foundations.HeightHeat.average_pos hs₂ h.continuous.measurable hB' 0
  have hp' := Foundations.HeightHeat.average_pos hs h.continuous.measurable hB' 0
  have hc : (∫ y : Plane, heatKernel s (0 - y) * Real.exp (h y)) ≤
      2 * ∫ y : Plane, heatKernel (2 * s) (0 - y) * Real.exp (h y) := by
    rw [← integral_const_mul]
    apply integral_mono hi (hi₂.const_mul _)
    intro x
    dsimp only
    rw [kernel_double hs]
    have hk := (Foundations.HeightHeat.kernel_pos hs₂ (0 - x)).le
    have he := Real.exp_le_one_iff.mpr (show -‖(0 : Plane) - x‖ ^ 2 / (4 * s) ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have h := mul_le_mul_of_nonneg_right he (mul_nonneg hk (Real.exp_pos (h x)).le)
    linarith only [show _ ≤ _ from mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)]
  have he := Real.log_le_log hp' hc
  rw [Real.log_mul (by norm_num) hp.ne'] at he
  exact sub_nonneg.mpr he

end KPZ.Comparison
