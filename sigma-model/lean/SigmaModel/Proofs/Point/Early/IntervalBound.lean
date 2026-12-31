module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Integrating the uniform derivative majorant of l.point.early, L7775–L7791. -/

public section

open MeasureTheory Set

namespace SigmaModel.PointEarlyTools

/-- A continuous function with a bounded derivative on a half-open interval has integrable
absolute derivative and a uniform bound on its change up to the right endpoint. -/
theorem interval_derivative_bound {F : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hc : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioc a b, DifferentiableAt ℝ F t ∧ |deriv F t| ≤ K) :
    IntervalIntegrable (fun t => |deriv F t|) volume a b ∧
      (∫ t in a..b, |deriv F t|) ≤ K * (b - a) ∧
      ∀ t ∈ Icc a b, |F t - F b| ≤ K * (b - a) := by
  have hbnd : ∀ t ∈ Ioc a b, ‖|deriv F t|‖ ≤ K := by
    intro t ht
    simpa only [Real.norm_eq_abs, abs_abs] using (hd t ht).2
  have hi : IntervalIntegrable (fun t => |deriv F t|) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hconst : IntegrableOn (fun _ : ℝ => K) (Ioc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp intervalIntegrable_const
    have hm : Measurable (fun t => |deriv F t|) :=
      continuous_abs.measurable.comp (measurable_deriv F)
    apply hconst.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact hbnd t ht
  refine ⟨hi, ?_, ?_⟩
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => |deriv F t|) (a := a) (b := b) (C := K) (by
        rw [uIoc_of_le hab]
        exact hbnd)
    rw [abs_of_nonneg (sub_nonneg.mpr hab), Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  · intro t ht
    rcases ht.2.eq_or_lt with he | ht'
    · rw [he, sub_self, abs_zero]
      positivity
    obtain ⟨c, htc, hslope⟩ := exists_deriv_eq_slope F ht'
      (hc.mono (Icc_subset_Icc_left ht.1)) (fun s hs =>
        (hd s ⟨ht.1.trans_lt hs.1, hs.2.le⟩).1.differentiableWithinAt)
    have h := (hd c ⟨ht.1.trans_lt htc.1, htc.2.le⟩).2
    rw [hslope, abs_div, abs_of_pos (sub_pos.mpr ht')] at h
    have h' := (div_le_iff₀ (sub_pos.mpr ht')).mp h
    rw [abs_sub_comm]
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hK)

end SigmaModel.PointEarlyTools
