module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A linear equation from the cutoff zero

Paper `paper/phi44eps.tex`, lines 4474–4503. A solution of `s u'(s) = a(s) u(s) + f(s)` on `(0,r]` which vanishes faster than the homogeneous solution as `s → 0` is
`u(r) = ∫_0^r exp(∫_s^r a(t) dt/t) f(s) ds/s`.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace Phi44Eps.Proofs.SmallEps

variable {a : ℝ → ℝ} {r M : ℝ}

theorem intervalIntegrable_div (ha : ∀ s, 0 < s → ContinuousAt a s) {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) : IntervalIntegrable (fun t => a t / t) volume s r := by
  refine ContinuousOn.intervalIntegrable fun t ht => ?_
  rw [uIcc_of_le hsr] at ht
  have ht0 : 0 < t := hs.trans_le ht.1
  exact ((ha t ht0).div continuousAt_id ht0.ne').continuousWithinAt

/-- The factor `exp(∫_s^r a dt/t)` is at most `(r/s)^M` if `a ≤ M`. -/
theorem exp_integral_le (ha : ∀ s, 0 < s → ContinuousAt a s) {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hM : ∀ t ∈ Icc s r, a t ≤ M) :
    Real.exp (∫ t in s..r, a t / t) ≤ (r / s) ^ M := by
  have hr : 0 < r := hs.trans_le hsr
  have hc : ∀ s, 0 < s → ContinuousAt (fun _ : ℝ => M) s := fun _ _ => continuousAt_const
  have h : ∫ t in s..r, a t / t ≤ ∫ t in s..r, M / t := by
    refine intervalIntegral.integral_mono_on hsr (intervalIntegrable_div ha hs hsr) (intervalIntegrable_div hc hs hsr) fun t ht => ?_
    exact div_le_div_of_nonneg_right (hM t ht) (hs.le.trans ht.1)
  have h2 : ∫ t in s..r, M / t = Real.log (r / s) * M := by
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hs hr, mul_comm]
    rfl
  rw [Real.rpow_def_of_pos (div_pos hr hs), Real.exp_le_exp]
  exact h.trans_eq h2

theorem hasDerivAt_exp_integral (ha : ∀ s, 0 < s → ContinuousAt a s) {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    HasDerivAt (fun s => Real.exp (∫ t in s..r, a t / t)) (Real.exp (∫ t in s..r, a t / t) * -(a s / s)) s := by
  have hc (t : ℝ) (ht : 0 < t) : ContinuousAt (fun t => a t / t) t := (ha t ht).div continuousAt_id ht.ne'
  have hm : StronglyMeasurableAtFilter (fun t => a t / t) (𝓝 s) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (fun t ht => (hc t ht).continuousWithinAt) s hs
  exact (intervalIntegral.integral_hasDerivAt_left (intervalIntegrable_div ha hs hsr) hm (hc s hs)).exp

/-- The solution of the linear equation whose initial value is lost. -/
theorem solve {u f : ℝ → ℝ} {B β : ℝ} (hr : 0 < r) (ha : ∀ s, 0 < s → ContinuousAt a s) (hu : ∀ s, 0 < s → HasDerivAt u (s⁻¹ * (a s * u s + f s)) s)
    (hM : ∀ s ∈ Ioc 0 r, a s ≤ M) (hB : ∀ s ∈ Ioc 0 r, |u s| ≤ B * s ^ β) (hβ : M < β)
    (hi : IntegrableOn (fun s => Real.exp (∫ t in s..r, a t / t) * (f s / s)) (Ioc 0 r)) :
    u r = ∫ s in Ioc 0 r, Real.exp (∫ t in s..r, a t / t) * (f s / s) := by
  have hd (s : ℝ) (hs : 0 < s) (hsr : s ≤ r) : HasDerivAt (fun s => Real.exp (∫ t in s..r, a t / t) * u s) (Real.exp (∫ t in s..r, a t / t) * (f s / s)) s := by
    refine ((hasDerivAt_exp_integral ha hs hsr).mul (hu s hs)).congr_deriv ?_
    have := hs.ne'
    field_simp
    ring
  have h0 : Tendsto (fun s => Real.exp (∫ t in s..r, a t / t) * u s) (𝓝[>] 0) (𝓝 0) := by
    have hl : Tendsto (fun s : ℝ => B * r ^ M * s ^ (β - M)) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (β - M) (Or.inr (sub_pos.2 hβ).le)).tendsto.const_mul (B * r ^ M)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Real.zero_rpow (sub_pos.2 hβ).ne', mul_zero] at this
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [Ioc_mem_nhdsGT hr] with s hs
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    refine (mul_le_mul (exp_integral_le ha hs.1 hs.2 fun t ht => hM t ⟨hs.1.trans_le ht.1, ht.2⟩) (hB s hs) (abs_nonneg _) (by have := hs.1; positivity)).trans_eq ?_
    rw [Real.div_rpow hr.le hs.1.le, Real.rpow_sub hs.1]
    ring
  have h1 := (hd r hr le_rfl).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio r))
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr (fun s hs => hd s hs.1 hs.2.le) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2 hi) h0 h1
  rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_same, Real.exp_zero, one_mul, sub_zero] at h2
  exact h2.symm

end Phi44Eps.Proofs.SmallEps
