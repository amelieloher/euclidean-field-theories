module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith

/-!
# The time measure for the comparison terms

Its mass is at most three, as used in Step 4 of the proof of Proposition 5.15.
-/

open Filter MeasureTheory Set
open scoped ENNReal Interval

namespace KPZ.Interval

/-- The factor from the spatial derivative bound for a backward trial. -/
@[expose] public noncomputable def timeWeight (T t : ℝ) : ℝ :=
  1 + (Real.sqrt (T-t))⁻¹

public theorem timeWeight_pos (T t : ℝ) : 0 < timeWeight T t :=
  zero_lt_one.trans_le (le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _)))

public theorem measurable_timeWeight (T : ℝ) : Measurable (timeWeight T) :=
  measurable_const.add ((Real.continuous_sqrt.measurable.comp
    (measurable_const.sub measurable_id)).inv)

public theorem timeWeight_mass {T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1) :
    ((volume.restrict (Ioo 0 T)).withDensity (fun t => ENNReal.ofReal (timeWeight T t))) univ ≤ 3 := by
  let ν := volume.restrict (Ioo 0 T)
  have he {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x)⁻¹ = x ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hx]
  have hi : IntervalIntegrable (fun r : ℝ => r ^ (-(1/2) : ℝ)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hj : IntervalIntegrable (fun r : ℝ => (T-r) ^ (-(1/2) : ℝ)) volume 0 T := by
    simpa only [sub_self, sub_zero, Function.comp_def] using (hi.comp_sub_left T enorm_ne_top).symm
  have hiw : Integrable (timeWeight T) ν := by
    refine ((integrable_const 1).add (hj.1.mono_set Ioo_subset_Ioc_self)).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 T) measurableSet_Ioo]
      with r hr
    exact congrArg (1 + ·) (he (sub_nonneg.mpr hr.2.le)).symm
  have hval : (∫ t, timeWeight T t ∂ν) = T + 2 * Real.sqrt T := by
    rw [show (∫ t, timeWeight T t ∂ν) = ∫ t in (0 : ℝ)..T, timeWeight T t by
      rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo] ]
    have hW : (∫ t in (0 : ℝ)..T, timeWeight T t) =
        ∫ t in (0 : ℝ)..T, (1 + (T-t) ^ (-(1/2) : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hT] at ht
      exact congrArg (1 + ·) (he (sub_nonneg.mpr ht.2))
    rw [hW, intervalIntegral.integral_add intervalIntegrable_const hj,
      intervalIntegral.integral_const, intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1/2) : ℝ)) T, sub_self, sub_zero,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1/2))), Real.sqrt_eq_rpow]
    norm_num [Real.zero_rpow]
    ring
  change (ν.withDensity _) univ ≤ _
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
    hiw (ae_of_all _ fun t => (timeWeight_pos T t).le), hval]
  have hs : Real.sqrt T ≤ 1 := (Real.sqrt_le_sqrt hT₁).trans_eq Real.sqrt_one
  exact (ENNReal.ofReal_le_ofReal (show T + 2 * Real.sqrt T ≤ 3 by linarith)).trans_eq (by norm_num)

end KPZ.Interval
