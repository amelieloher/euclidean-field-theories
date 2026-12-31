module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The time integrals of the subordination formula

For `0 < β < 1` and `s ≥ 0`: `∫₀^∞ (1 - e^{-ts}) t^{-1-β} dt = Γ(1-β) s^β / β` (`paper/phi44eps.tex`, line 173, with `β = α/2`), by parts; and the derivative of an integral
over `(a,∞)` in `a`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Phi44Eps.Proofs.Kernels

/-- The function that dominates the subordination integrals is integrable. -/
theorem integrableOn_min_mul_rpow {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {M : ℝ} (hM : 0 ≤ M) :
    IntegrableOn (fun t : ℝ => min 1 (M * t) * t ^ (-1 - β)) (Ioi 0) := by
  have hmeas : Measurable fun t : ℝ => min 1 (M * t) * t ^ (-1 - β) := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun t : ℝ => M * t ^ (-β)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul M
    refine Integrable.mono' h hmeas.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht => ?_))
    have ht0 : 0 < t := ht.1
    have hp : t * t ^ (-1 - β) = t ^ (-β) := by
      nth_rewrite 1 [← Real.rpow_one t]
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    rw [Real.norm_of_nonneg (by positivity), ← hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  · refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -1 - β) (by linarith) one_pos) hmeas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
    have ht0 : 0 < t := one_pos.trans ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (min_le_left _ _)

theorem one_sub_exp_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t * s) := by
  rw [sub_nonneg, Real.exp_le_one_iff]
  nlinarith [mul_nonneg ht hs]

theorem one_sub_exp_le_min {s t M : ℝ} (hsM : s ≤ M) (ht : 0 ≤ t) : 1 - Real.exp (-t * s) ≤ min 1 (M * t) := by
  refine le_min (by linarith [Real.exp_pos (-t * s)]) ?_
  have h := Real.add_one_le_exp (-t * s)
  nlinarith [mul_le_mul_of_nonneg_right hsM ht]

theorem integrableOn_one_sub_exp {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun t : ℝ => (1 - Real.exp (-t * s)) * t ^ (-1 - β)) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_min_mul_rpow hβ hβ1 hs) (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t (ht : 0 < t) => ?_))
  have hp : 0 ≤ t ^ (-1 - β) := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (one_sub_exp_nonneg hs ht.le) hp)]
  exact mul_le_mul_of_nonneg_right (one_sub_exp_le_min le_rfl ht.le) hp

/-- The subordination formula for one number. -/
theorem integral_one_sub_exp {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t * s)) * t ^ (-1 - β) = Real.Gamma (1 - β) / β * s ^ β := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [Real.zero_rpow hβ.ne']
  have hG : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (by linarith)
  have hexp := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - β) (by linarith) hs
  have hint : IntegrableOn (fun t : ℝ => t ^ (1 - β - 1) * Real.exp (-(s * t))) (Ioi 0) :=
    .of_integral_ne_zero (by rw [hexp]; positivity)
  have he (t : ℝ) : s * Real.exp (-t * s) * (-(t ^ (-β) / β)) = -(s / β) * (t ^ (1 - β - 1) * Real.exp (-(s * t))) := by
    rw [show 1 - β - 1 = -β by ring, show -(s * t) = -t * s by ring]
    ring
  have hu (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t * s)) (s * Real.exp (-t * s)) t := by
    have h : HasDerivAt (fun t : ℝ => -t * s) (-1 * s) t := (hasDerivAt_neg t).mul_const s
    exact (h.exp.const_sub 1).congr_deriv (by ring)
  have hv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt (fun t : ℝ => -(t ^ (-β) / β)) (t ^ (-1 - β)) t := by
    have h := ((Real.hasDerivAt_rpow_const (p := -β) (Or.inl (ne_of_gt ht))).div_const β).neg
    refine h.congr_deriv ?_
    rw [show -β - 1 = -1 - β by ring]
    field_simp
  have hbound (t : ℝ) (ht : 0 < t) : ‖(1 - Real.exp (-t * s)) * (-(t ^ (-β) / β))‖ ≤ min 1 (s * t) * (t ^ (-β) / β) := by
    have hp : 0 ≤ t ^ (-β) / β := by positivity
    rw [norm_mul, norm_neg, Real.norm_of_nonneg hp, Real.norm_of_nonneg (one_sub_exp_nonneg hs.le ht.le)]
    exact mul_le_mul_of_nonneg_right (one_sub_exp_le_min le_rfl ht.le) hp
  have h0 : Tendsto ((fun t : ℝ => 1 - Real.exp (-t * s)) * fun t : ℝ => -(t ^ (-β) / β)) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => s / β * t ^ (1 - β)) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => s / β * t ^ (1 - β)) (𝓝 0) (𝓝 (s / β * (0 : ℝ) ^ (1 - β))) :=
        ((Real.continuousAt_rpow_const 0 (1 - β) (Or.inr (by linarith))).tendsto).const_mul _
      rw [Real.zero_rpow (by linarith), mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => (hbound t ht).trans ?_) hlim
    have hp : t ^ (1 - β) = t * t ^ (-β) := by rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
    calc
      _ ≤ s * t * (t ^ (-β) / β) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by rw [hp]; ring
  have htop : Tendsto ((fun t : ℝ => 1 - Real.exp (-t * s)) * fun t : ℝ => -(t ^ (-β) / β)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => t ^ (-β) / β) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop hβ).div_const β
      rwa [zero_div] at h
    refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun t ht => (hbound t ht).trans ?_) hlim
    exact mul_le_of_le_one_left (by positivity) (min_le_left _ _)
  have hparts := integral_Ioi_mul_deriv_eq_deriv_mul hu hv (integrableOn_one_sub_exp hβ hβ1 hs.le)
    ((hint.const_mul (-(s / β))).congr (.of_forall fun t => (he t).symm)) h0 htop
  rw [hparts]
  simp_rw [he]
  rw [integral_const_mul, hexp]
  have hs' : s * (1 / s) ^ (1 - β) = s ^ β := by
    rw [one_div, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
    nth_rewrite 1 [← Real.rpow_one s]
    rw [← Real.rpow_add hs]
    congr 1
    ring
  rw [← hs']
  ring

/-- The derivative of the integral over `(a,∞)` in `a > 0`. -/
theorem hasDerivAt_integral_Ioi {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0)) (hf : ∀ b, 0 < b → IntegrableOn f (Ioi b)) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun b => ∫ t in Ioi b, f t) (-f a) a := by
  have h : HasDerivAt (fun b => ∫ t in a..b, f t) (f a) a :=
    intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      (hc.stronglyMeasurableAtFilter isOpen_Ioi a ha) (hc.continuousAt (Ioi_mem_nhds ha))
  refine (h.const_sub (∫ t in Ioi a, f t)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ha] with b hb
  rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hf a ha) (hf b hb)]
  ring

end Phi44Eps.Proofs.Kernels
