module

public import KPZ.Defs.Plane
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# The heat kernel at time two is the square of the heat kernel at time one

`∫ p_1(-y) p_1(y) dy = p_2(0)`, the case `T = 2` of `GrowthObservable`. It is the identity
`BridgeSplit` for the constant functionals, which says that the joining density integrates to one.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations.Law

theorem integral_heat_mul_heat :
    ∫ y : Plane, heatKernel 1 (0 - y) * heatKernel 1 y = heatKernel 2 0 := by
  have h := bridgeSplit 0 1 2 zero_lt_one one_lt_two 0 0 (fun _ => 1) (fun _ => 1)
    measurable_const measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at h
  have h2 : 0 < heatKernel 2 (0 : Plane) := KPZ.Foundations.HeightHeat.kernel_pos two_pos 0
  have h3 : ∫⁻ z : Plane, ENNReal.ofReal (heatKernel 1 (0 - z) * heatKernel 1 z) =
      ENNReal.ofReal (heatKernel 2 0) := by
    have h4 : ∀ z : Plane, ENNReal.ofReal (heatKernel (1 - 0) (z - 0) * heatKernel (2 - 1) (0 - z) /
        heatKernel (2 - 0) (0 - 0)) =
        ENNReal.ofReal (heatKernel 1 (0 - z) * heatKernel 1 z / heatKernel 2 0) := fun z => by
      norm_num only [sub_zero, sub_self]
      rw [mul_comm (heatKernel 1 z)]
    simp only [h4] at h
    calc ∫⁻ z : Plane, ENNReal.ofReal (heatKernel 1 (0 - z) * heatKernel 1 z)
        = ∫⁻ z : Plane, ENNReal.ofReal (heatKernel 2 0) *
            ENNReal.ofReal (heatKernel 1 (0 - z) * heatKernel 1 z / heatKernel 2 0) := by
          refine lintegral_congr fun z => ?_
          rw [← ENNReal.ofReal_mul h2.le, mul_div_cancel₀ _ h2.ne']
      _ = ENNReal.ofReal (heatKernel 2 0) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← h, mul_one]
  have hm : Measurable fun z : Plane => heatKernel 1 (0 - z) * heatKernel 1 z := by
    unfold heatKernel; fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z =>
    mul_nonneg (KPZ.Foundations.HeightHeat.kernel_pos one_pos _).le
      (KPZ.Foundations.HeightHeat.kernel_pos one_pos _).le) hm.aestronglyMeasurable, h3,
    ENNReal.toReal_ofReal h2.le]

end KPZ.Foundations.Law
