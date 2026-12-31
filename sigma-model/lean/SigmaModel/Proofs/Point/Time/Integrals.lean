module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integral bounds for PointTimeAnchor and PointTimeIntegral (L7863–L7871). -/

public section

open MeasureTheory Set Real

namespace SigmaModel.PointTime

/-- A normalized inverse-square-root majorant integrates to twice its coefficient
times the length of the interval. -/
theorem integral_le_inv_sqrt {f : ℝ → ℝ} (hf : Continuous f) {T D : ℝ} (hT : 0 < T)
    (h : ∀ u ∈ Ioo (0 : ℝ) 1, f (T * u) ≤ D * u ^ (-(1 / 2) : ℝ)) :
    (∫ t in (0 : ℝ)..T, f t) ≤ 2 * T * D := by
  have hfc : Continuous (fun u : ℝ => f (T * u)) := hf.comp (continuous_const.mul continuous_id)
  have hg : IntervalIntegrable (fun u : ℝ => D * u ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num :
      -1 < -(1 / 2 : ℝ))).const_mul D
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (hfc.intervalIntegrable 0 1) hg h
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    one_rpow, zero_rpow (by norm_num : -(1 / 2 : ℝ) + 1 ≠ 0)] at hi
  have he := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) f hT.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at he
  rw [he] at hi
  have hh := (inv_mul_le_iff₀ hT).mp hi
  linarith

/-- A nonincreasing continuous function dominates its final value on a positive interval. -/
theorem integral_lower {f : ℝ → ℝ} (hf : Continuous f) (hm : Antitone f)
    {T : ℝ} (hT : 0 ≤ T) :
    T * f T ≤ ∫ t in (0 : ℝ)..T, f t := by
  have hh := intervalIntegral.integral_mono_on (μ := volume) hT
    (continuous_const.intervalIntegrable 0 T) (hf.intervalIntegrable 0 T)
    (fun x hx => hm hx.2 : ∀ x ∈ Icc (0 : ℝ) T, (fun _ : ℝ => f T) x ≤ f x)
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hh

/-- Extend or shorten a nonnegative, nonincreasing continuous function's time integral. -/
theorem integral_compare {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hm : Antitone f) {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) :
    min S T * f T ≤ (∫ t in (0 : ℝ)..S, f t) ∧
      (∫ t in (0 : ℝ)..S, f t) ≤ (∫ t in (0 : ℝ)..T, f t) + max (S - T) 0 * f T := by
  by_cases hST : S ≤ T
  · rw [min_eq_left hST, max_eq_right (sub_nonpos.mpr hST), zero_mul, add_zero]
    refine ⟨?_, intervalIntegral.integral_mono_interval le_rfl hS hST
      (Filter.Eventually.of_forall hn) (hf.intervalIntegrable 0 T)⟩
    exact (mul_le_mul_of_nonneg_left (hm hST) hS).trans (integral_lower hf hm hS)
  · have hTS : T ≤ S := le_of_not_ge hST
    rw [min_eq_right hTS, max_eq_left (sub_nonneg.mpr hTS)]
    refine ⟨(integral_lower hf hm hT).trans
      (intervalIntegral.integral_mono_interval le_rfl hT hTS
        (Filter.Eventually.of_forall hn) (hf.intervalIntegrable 0 S)), ?_⟩
    have hh := intervalIntegral.integral_mono_on (μ := volume) hTS (hf.intervalIntegrable T S)
      (continuous_const.intervalIntegrable T S)
      (fun x hx => hm hx.1 : ∀ x ∈ Icc T S, f x ≤ (fun _ : ℝ => f T) x)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hh
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 T) (hf.intervalIntegrable T S)]
    linarith

end SigmaModel.PointTime
