module

public import Phi44.Defs.P1b.Dynamics
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A smooth Fourier heat multiplier

With Mathlib's (2π)-normalised Fourier transform, the multiplier of the
forward heat flow in paper line 4991 is `exp (-(2 * π)² * ην * t * ‖q‖²)`.
A smooth extension of the exponential to negative arguments keeps the
joint time-frequency multiplier of temperate growth.
-/

open Filter Function Real Set Topology
open scoped SchwartzMap ContDiff

namespace Phi44.Proofs.Linear

/-- Smoothly extend `exp (-s)` from the nonnegative axis with bounded derivatives. -/
@[expose] public noncomputable def decayExtension (s : ℝ) : ℝ :=
  Real.smoothTransition (s + 2) * Real.exp (-s)

private theorem decayExtension_smooth : ContDiff ℝ ∞ decayExtension := by
  unfold decayExtension
  exact ((@Real.smoothTransition.contDiff ⊤).comp
    (contDiff_id.add (contDiff_const (c := (2 : ℝ))))).mul
    (Real.contDiff_exp.comp contDiff_id.neg)

public theorem decayExtension_eq_exp {s : ℝ} (hs : -1 ≤ s) :
    decayExtension s = Real.exp (-s) := by
  rw [decayExtension, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private theorem decayExtension_growth : decayExtension.HasTemperateGrowth := by
  refine ⟨decayExtension_smooth, fun n => ?_⟩
  have hc : Continuous (fun x => ‖iteratedFDeriv ℝ n decayExtension x‖) :=
    (decayExtension_smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-3 : ℝ) ≤ 0)) hc.continuousOn
  let C := max 1 ‖iteratedFDeriv ℝ n decayExtension x‖
  refine ⟨0, C, ?_⟩
  intro s
  rw [pow_zero, mul_one]
  by_cases hs : s ∈ Icc (-3 : ℝ) 0
  · exact (hx hs).trans (le_max_right _ _)
  by_cases h : s < -3
  · have hh : decayExtension =ᶠ[𝓝 s] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds (show s < -2 by linarith)] with u hu
      rw [decayExtension, Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.mp hu]), zero_mul]
    rw [(hh.iteratedFDeriv ℝ n).eq_of_nhds, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    change ‖iteratedDeriv n (0 : ℝ → ℝ) s‖ ≤ C
    rw [iteratedDeriv_const_zero, norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  · have hpos : 0 < s := lt_of_not_ge (fun h₀ => hs ⟨le_of_not_gt h, h₀⟩)
    have hh : decayExtension =ᶠ[𝓝 s] fun u => Real.exp ((-1 : ℝ) * u) := by
      filter_upwards [Ioi_mem_nhds hpos] with u hu
      rw [decayExtension_eq_exp (by linarith [mem_Ioi.mp hu]), neg_one_mul]
    rw [(hh.iteratedFDeriv ℝ n).eq_of_nhds, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_exp_const_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (Real.exp_le_one_iff.mpr (by linarith)).trans (le_max_left _ _)

/-- The heat multiplier extended smoothly across time zero. -/
@[expose] public noncomputable def heatMultiplier (a : ℝ) (z : ℝ × Space) : ℝ :=
  decayExtension (a * z.1 * ‖z.2‖ ^ 2)

public theorem heatMultiplier_growth (a : ℝ) : (heatMultiplier a).HasTemperateGrowth := by
  refine decayExtension_growth.comp (f := fun z : ℝ × Space => a * z.1 * ‖z.2‖ ^ 2) ?_
  have h₁ : (fun z : ℝ × Space => z.1).HasTemperateGrowth :=
    (ContinuousLinearMap.fst ℝ ℝ Space).hasTemperateGrowth
  have h₂ : (fun z : ℝ × Space => z.2).HasTemperateGrowth :=
    (ContinuousLinearMap.snd ℝ ℝ Space).hasTemperateGrowth
  have hh : (fun x : Space => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  exact ((Function.HasTemperateGrowth.const a).mul h₁).mul (hh.comp h₂)

public theorem heatMultiplier_slice_growth (a t : ℝ) :
    (fun x : Space => heatMultiplier a (t, x)).HasTemperateGrowth := by
  have h := (ContinuousLinearMap.inr ℝ ℝ Space).hasTemperateGrowth
  refine (heatMultiplier_growth a).comp ?_
  simpa only [Pi.add_def, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero]
    using (Function.HasTemperateGrowth.const (t, (0 : Space))).add h

public theorem heatMultiplier_hasDerivAt {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (x : Space) :
    HasDerivAt (fun s => heatMultiplier a (s, x))
      ((-a * ‖x‖ ^ 2) * heatMultiplier a (t, x)) t := by
  have harg : 0 ≤ a * t * ‖x‖ ^ 2 := by positivity
  have hct : Continuous (fun s : ℝ => a * s * ‖x‖ ^ 2) := by fun_prop
  have he : (fun s => heatMultiplier a (s, x)) =ᶠ[𝓝 t]
      fun s => Real.exp (-(a * s * ‖x‖ ^ 2)) := by
    have hh : ∀ᶠ s in 𝓝 t, -1 < a * s * ‖x‖ ^ 2 :=
      hct.continuousAt (x := t) (Ioi_mem_nhds (show -1 < a * t * ‖x‖ ^ 2 by linarith))
    filter_upwards [hh]
      with s hs
    exact decayExtension_eq_exp hs.le
  have hd := ((((hasDerivAt_id t).const_mul a).mul_const (‖x‖ ^ 2)).neg).exp
  convert hd.congr_of_eventuallyEq he using 1
  rw [show heatMultiplier a (t, x) = Real.exp (-(a * t * ‖x‖ ^ 2)) from
    decayExtension_eq_exp (by linarith)]
  simp only [Pi.neg_apply, id_eq, mul_one]
  ring

end Phi44.Proofs.Linear
