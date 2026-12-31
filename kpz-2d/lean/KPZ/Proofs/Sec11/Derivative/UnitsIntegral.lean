module

public import KPZ.Defs.Plane
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The planar mass change of units -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.DerivativeProof

/-- Under the change of variables `z = r • x`, planar volume contributes
a factor of `r²`. -/
public theorem plane_lintegral_rescale {r : ℝ} (hr : 0 < r) {f : Plane → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, f z) = ENNReal.ofReal (r ^ 2) * ∫⁻ x, f (r • x) := by
  have hh := Measure.map_addHaar_smul (volume : Measure Plane) hr.ne'
  have hrk : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rw [hrk, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg r))] at hh
  have hm := lintegral_map (μ := (volume : Measure Plane)) hf (measurable_const_smul (α := Plane) r)
  rw [hh, lintegral_smul_measure, smul_eq_mul] at hm
  rw [← hm, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg r),
    mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), ENNReal.ofReal_one, one_mul]

end KPZ.DerivativeProof
