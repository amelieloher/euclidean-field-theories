module

public import SigmaModel.Defs.Compact.Tests
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Penalty calculus (P2:L891–897)
Smoothness, nonnegativity and the flat core of the literal penalty.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace SigmaModel.Compact

theorem smooth_interval_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ENat)) f)
    (a : ℝ) : ContDiff ℝ (↑(⊤ : ENat)) (fun u => ∫ v in a..u, f v) := by
  have hd (u : ℝ) : HasDerivAt (fun t => ∫ v in a..t, f v) (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun u => (hd u).differentiableAt, ?_⟩
  have he : deriv (fun t => ∫ v in a..t, f v) = f := funext fun u => (hd u).deriv
  rw [he]
  exact hf

private theorem smooth_growth_integrand (f : PassProfile 1 2) :
    ContDiff ℝ (↑(⊤ : ENat)) (fun u : ℝ => (1 - f.f u) / u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  by_cases hu : u = 0
  · subst u
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    rw [f.one _ hv.le, sub_self, zero_div]
  · exact (contDiffAt_const.sub f.smooth.contDiffAt).div contDiffAt_id hu

theorem growth_smooth (f : PassProfile 1 2) :
    ContDiff ℝ (↑(⊤ : ENat)) (growth (fun u => 1 - f.f u)) := by
  unfold growth
  exact (contDiff_const.mul (smooth_interval_primitive (smooth_growth_integrand f) 0)).exp

theorem penalty_smooth (d : Tests) (s : ℝ) :
    ContDiff ℝ (↑(⊤ : ENat)) (d.B s) := by
  unfold Tests.B penalty
  have hg : ContDiff ℝ (↑(⊤ : ENat))
      (fun v : ℝ => growth (fun u => 1 - d.penProfile.f u) (v / s) - 1) :=
    ((growth_smooth d.penProfile).comp (contDiff_id.div_const s)).sub contDiff_const
  exact (smooth_interval_primitive hg 0).comp (by fun_prop)

theorem penalty_nonneg (d : Tests) {s t : ℝ} (hs : 0 < s) : 0 ≤ d.B s t := by
  unfold Tests.B penalty
  refine intervalIntegral.integral_nonneg (by positivity) ?_
  intro v hv
  unfold growth
  have : 0 ≤ ∫ u in (0 : ℝ)..v / s, (1 - d.penProfile.f u) / u := by
    refine intervalIntegral.integral_nonneg (div_nonneg hv.1 hs.le) ?_
    intro u hu
    exact div_nonneg (by linarith [(d.penProfile.bounds u).2]) hu.1
  linarith [Real.one_le_exp (x := (1 / 4) * ∫ u in (0 : ℝ)..v / s,
    (1 - d.penProfile.f u) / u) (by positivity)]

theorem penalty_zero (d : Tests) {s t : ℝ} (hs : 0 < s) (ht : t ^ 2 / 2 ≤ s) :
    d.B s t = 0 := by
  unfold Tests.B penalty
  rw [intervalIntegral.integral_congr (g := fun _ => 0)]
  · simp
  · intro v hv
    rw [uIcc_of_le (by positivity)] at hv
    have hv' : v / s ≤ 1 := (div_le_one hs).mpr (hv.2.trans ht)
    have hv₀ : 0 ≤ v / s := div_nonneg hv.1 hs.le
    change Real.exp ((1 / 4) * ∫ u in (0 : ℝ)..v / s, (1 - d.penProfile.f u) / u) - 1 = 0
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro u hu
      rw [uIcc_of_le hv₀] at hu
      change (1 - d.penProfile.f u) / u = 0
      rw [d.penProfile.one _ (hu.2.trans hv'), sub_self, zero_div]

end SigmaModel.Compact
