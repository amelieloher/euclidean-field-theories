module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Exponential

/-!
# Time integrals of bounded rates

Measurability and time increments are valid for bounded measurable rates,
including the time-dependent tests and the normalized covariance rate.
-/

open Filter MeasureTheory Set
open scoped Interval

namespace KPZ.Foundations.InterpolationMain

variable {A : Type*} [MeasurableSpace A]

public theorem measurable_timeIntegral {f : ℝ × A → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℝ × A => ∫ r in (0 : ℝ)..p.1, f (r, p.2)) := by
  let X := (ℝ × A) × ℝ
  let H (p : X) := f (p.2, p.1.2)
  have hH : Measurable H := hf.comp (measurable_snd.prodMk measurable_fst.snd)
  let U : Set X := {p | 0 < p.2 ∧ p.2 ≤ p.1.1}
  let V : Set X := {p | p.1.1 < p.2 ∧ p.2 ≤ 0}
  have hU : MeasurableSet U := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst)
  have hV : MeasurableSet V := (measurableSet_lt measurable_fst.fst measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)
  have hs (p : ℝ × A) :
      (∫ r in (0 : ℝ)..p.1, f (r, p.2)) =
        (∫ r, U.indicator H (p, r)) - ∫ r, V.indicator H (p, r) := by
    simp only [intervalIntegral, ← integral_indicator measurableSet_Ioc]
    rfl
  simp_rw [hs]
  exact ((hH.indicator hU).stronglyMeasurable.integral_prod_right').measurable.sub
    ((hH.indicator hV).stronglyMeasurable.integral_prod_right').measurable

public theorem intervalIntegrable_bounded {f : ℝ → ℝ} (hf : Measurable f)
    {s t C : ℝ} (hC : ∀ r ∈ Ι s t, ‖f r‖ ≤ C) :
    IntervalIntegrable f volume s t := by
  rw [intervalIntegrable_iff]
  have hi : IntegrableOn (fun _ : ℝ => C) (Ι s t) volume :=
    intervalIntegrable_iff.mp intervalIntegrable_const
  exact hi.mono'
    hf.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_uIoc).mono fun r hr => hC r hr)

public theorem norm_step_integral {f : ℝ → ℝ} {s t C : ℝ} (hst : s ≤ t)
    (hC : ∀ r ∈ Ioc s t, ‖f r‖ ≤ C) : ‖∫ r in s..t, f r‖ ≤ C * (t - s) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (uIoc_of_le hst ▸ hC : ∀ r ∈ Ι s t, ‖f r‖ ≤ C)
  rwa [abs_of_nonneg (sub_nonneg.mpr hst)] at h

public theorem exp_increment {L x y : ℝ} (hx : x ≤ L) (hy : y ≤ L) :
    ‖Real.exp y - Real.exp x‖ ≤ Real.exp L * ‖y - x‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => Real.differentiableAt_exp)
  · intro z hz
    rw [← norm_deriv_eq_norm_fderiv, Real.deriv_exp, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr hz
  · exact convex_Iic L
  · exact hx
  · exact hy

public theorem exp_taylor_error (x : ℝ) :
    ‖Real.exp x - 1 - x‖ ≤ Real.exp ‖x‖ * ‖x‖ ^ 2 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  have he : (∑ i ∈ Finset.range 2, (x : ℂ) ^ i / (i.factorial : ℂ)) = 1 + x := by
    norm_num [Finset.sum_range_succ]
  rw [he, Complex.norm_real, ← Complex.ofReal_exp,
    ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real,
    ← sub_sub] at h
  exact h.trans_eq (mul_comm _ _)

end KPZ.Foundations.InterpolationMain
