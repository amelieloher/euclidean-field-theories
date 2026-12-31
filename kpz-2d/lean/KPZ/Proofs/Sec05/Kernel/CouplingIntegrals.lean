module

import KPZ.Proofs.Common.Coupling
public import KPZ.Proofs.Sec05.Kernel.Coupling
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Integrals of the running coupling

In physical time the radius `√s` dominates the actual bridge width. The reciprocal
coupling identity gives the two antiderivatives from Step 3 of the proof of Proposition 5.6
directly in the variable `s`.
-/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace KPZ.Kernel

@[expose] public noncomputable def runningFactor (u s : ℝ) : ℝ :=
  1 - u / (4 * Real.pi) * Real.log s

@[expose] public noncomputable def runningCoupling (u s : ℝ) : ℝ :=
  u / runningFactor u s

private theorem one_le_runningFactor {u s : ℝ} (hu : 0 ≤ u) (hs : 0 < s) (hs₁ : s ≤ 1) :
    1 ≤ runningFactor u s := by
  have ht := Real.log_nonpos hs.le hs₁
  unfold runningFactor
  linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ u / (4 * Real.pi) by positivity) ht]

public theorem runningCoupling_pos {u s : ℝ} (hu : 0 < u) (hs : 0 < s) (hs₁ : s ≤ 1) :
    0 < runningCoupling u s :=
  div_pos hu (zero_lt_one.trans_le (one_le_runningFactor hu.le hs hs₁))

public theorem runningCoupling_le {u s : ℝ} (hu : 0 ≤ u) (hs : 0 < s) (hs₁ : s ≤ 1) :
    runningCoupling u s ≤ u :=
  div_le_self hu (one_le_runningFactor hu hs hs₁)

private theorem runningFactor_eq_gamma {η : Mollifier} {u₀ d v s : ℝ}
    (hw : WeakCoupling η u₀ d v) (hs : d ^ 2 ≤ s) :
    runningFactor (referenceCoupling η d v) s = gammaFactor η d v (Real.sqrt s) := by
  have hd : d ≤ Real.sqrt s := Real.le_sqrt_of_sq_le hs
  have hs₀ : 0 < s := (sq_pos_of_pos hw.d_pos).trans_le hs
  rw [runningFactor, gammaFactor, max_eq_left hd, one_div, Real.log_inv, Real.log_sqrt hs₀.le]
  ring

/-- At time `s`, the coupling at a width `r ≤ √s` is bounded by the running coupling. -/
public theorem coupling_width_le {η : Mollifier} {u₀ d v r s : ℝ}
    (hw : WeakCoupling η u₀ d v) (hd : d ≤ r) (hr : r ≤ Real.sqrt s) (hs₁ : s ≤ 1)
    (hu : referenceCoupling η (d / r) v * gammaFactor η d v r =
      referenceCoupling η d v) :
    referenceCoupling η (d / r) v ≤ runningCoupling (referenceCoupling η d v) s := by
  have hs : d ^ 2 ≤ s := by
    have hs' : 0 ≤ s := by
      by_contra! h
      rw [Real.sqrt_eq_zero_of_nonpos h.le] at hr
      linarith only [hw.d_pos, hd, hr]
    exact (pow_le_pow_left₀ hw.d_pos.le (hd.trans hr) 2).trans_eq (Real.sq_sqrt hs')
  have hs₀ : 0 < s := (sq_pos_of_pos hw.d_pos).trans_le hs
  have hr₀ := hw.d_pos.trans_le hd
  have hr₁ : r ≤ 1 := hr.trans (Real.sqrt_le_one.mpr hs₁)
  have hΓ := zero_lt_one.trans_le (one_le_gammaFactor hw hr₁)
  rw [(eq_div_iff hΓ.ne').2 hu, runningCoupling, runningFactor_eq_gamma hw hs]
  apply div_le_div_of_nonneg_left hw.coupling_pos.le
    (zero_lt_one.trans_le (one_le_gammaFactor hw (Real.sqrt_le_one.mpr hs₁)))
  simp only [gammaFactor, max_eq_left hd, max_eq_left (hd.trans hr)]
  have hh := Real.log_le_log (one_div_pos.mpr (Real.sqrt_pos.2 hs₀))
    (one_div_le_one_div_of_le hr₀ hr)
  exact add_le_add_right (mul_le_mul_of_nonneg_left hh
    (div_nonneg hw.coupling_pos.le (by positivity))) 1

private theorem hasDerivAt_runningCoupling {u s : ℝ} (hu : 0 < u) (hs : 0 < s) (hs₁ : s ≤ 1) :
    HasDerivAt (runningCoupling u) (runningCoupling u s ^ 2 / (4 * Real.pi * s)) s := by
  have hden : 0 < runningFactor u s :=
    zero_lt_one.trans_le (one_le_runningFactor hu.le hs hs₁)
  have h := ((Real.hasDerivAt_log hs.ne').const_mul (u / (4 * Real.pi))).const_sub 1
  have hed : HasDerivAt (runningFactor u) (-(u / (4 * Real.pi) * s⁻¹)) s := h
  have hh := (hasDerivAt_const s u).div hed hden.ne'
  unfold runningCoupling
  convert hh using 1
  field_simp [Real.pi_ne_zero, hs.ne', hden.ne']
  ring

public theorem continuousOn_runningCoupling {u : ℝ} (hu : 0 < u) :
    ContinuousOn (runningCoupling u) (Ioc 0 1) :=
  fun _ hs => (hasDerivAt_runningCoupling hu hs.1 hs.2).continuousAt.continuousWithinAt

public theorem runningCoupling_sq_integral {u a b : ℝ} (hu : 0 < u) (ha : 0 < a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ s in a..b, runningCoupling u s ^ 2 / (4 * Real.pi * s)) =
      runningCoupling u b - runningCoupling u a := by
  have hsub : uIcc a b ⊆ Ioc 0 1 := by
    rw [uIcc_of_le hab]
    exact fun _ h => ⟨ha.trans_le h.1, h.2.trans hb⟩
  have hc := (continuousOn_runningCoupling hu).mono hsub
  have hfi : IntervalIntegrable (fun s => runningCoupling u s ^ 2 / (4 * Real.pi * s)) volume a b :=
    (hc.pow 2 |>.div (continuous_const.mul continuous_id).continuousOn
      (fun s hs => mul_ne_zero (by positivity) (hsub hs).1.ne')).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hasDerivAt_runningCoupling hu (hsub hs).1 (hsub hs).2) hfi

private theorem runningCoupling_log_integral {u a b : ℝ} (hu : 0 < u) (ha : 0 < a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ s in a..b, runningCoupling u s / (4 * Real.pi * s)) =
      Real.log (runningCoupling u b) - Real.log (runningCoupling u a) := by
  have hsub : uIcc a b ⊆ Ioc 0 1 := by
    rw [uIcc_of_le hab]
    exact fun _ h => ⟨ha.trans_le h.1, h.2.trans hb⟩
  have hc := (continuousOn_runningCoupling hu).mono hsub
  have hfi : IntervalIntegrable (fun s => runningCoupling u s / (4 * Real.pi * s)) volume a b :=
    (hc.div (continuous_const.mul continuous_id).continuousOn
      (fun s hs => mul_ne_zero (by positivity) (hsub hs).1.ne')).intervalIntegrable
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hfi
  intro s hs
  have hpos := runningCoupling_pos hu (hsub hs).1 (hsub hs).2
  convert (hasDerivAt_runningCoupling hu (hsub hs).1 (hsub hs).2).log hpos.ne' using 1
  field_simp [Real.pi_ne_zero, (hsub hs).1.ne', hpos.ne']

/-- The antiderivative of the leading term creates exactly one endpoint factor. -/
public theorem runningCoupling_factor_integral {η : Mollifier} {u₀ d v a b : ℝ}
    (hw : WeakCoupling η u₀ d v) (ha : d ^ 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ s in a..b, runningCoupling (referenceCoupling η d v) s / (4 * Real.pi * s)) =
      Real.log (gammaFactor η d v (Real.sqrt a) / gammaFactor η d v (Real.sqrt b)) := by
  have ha₀ : 0 < a := (sq_pos_of_pos hw.d_pos).trans_le ha
  have hΓa : 0 < gammaFactor η d v (Real.sqrt a) :=
    zero_lt_one.trans_le (one_le_gammaFactor hw (Real.sqrt_le_one.mpr (hab.trans hb)))
  have hΓb : 0 < gammaFactor η d v (Real.sqrt b) :=
    zero_lt_one.trans_le (one_le_gammaFactor hw (Real.sqrt_le_one.mpr hb))
  rw [runningCoupling_log_integral hw.coupling_pos ha₀ hab hb, runningCoupling, runningCoupling,
    runningFactor_eq_gamma hw (ha.trans hab), runningFactor_eq_gamma hw ha,
    Real.log_div hw.coupling_pos.ne' hΓb.ne', Real.log_div hw.coupling_pos.ne' hΓa.ne',
    Real.log_div hΓa.ne' hΓb.ne']
  ring

end KPZ.Kernel
