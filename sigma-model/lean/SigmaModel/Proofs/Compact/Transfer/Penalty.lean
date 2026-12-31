module

public import SigmaModel.Defs.Compact.Tests
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Penalty monotonicity and the flat core, P2:L891–897, L1477–1480. -/

public section

open MeasureTheory
namespace SigmaModel.Compact

theorem growth_ge_one (f : PassProfile 1 2) {u : ℝ} (hu : 0 ≤ u) :
    1 ≤ growth (fun v => 1 - f.f v) u := by
  unfold growth
  apply Real.one_le_exp
  apply mul_nonneg (by norm_num)
  apply intervalIntegral.integral_nonneg hu
  intro v hv
  exact div_nonneg (sub_nonneg.mpr (f.bounds v).2) hv.1

theorem growth_continuous (f : PassProfile 1 2) :
    Continuous (growth (fun v => 1 - f.f v)) := by
  have h : Continuous (fun v : ℝ => (1 - f.f v) / v) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    by_cases hv : v = 0
    · subst v
      have he : (fun v : ℝ => (1 - f.f v) / v) =ᶠ[nhds 0] fun _ => 0 := by
        filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with z hz
        simp [f.one z hz.le]
      exact continuousAt_const.congr_of_eventuallyEq he
    · exact (continuousAt_const.sub f.smooth.continuous.continuousAt).div
        continuousAt_id hv
  unfold growth
  exact Real.continuous_exp.comp (continuous_const.mul
    (intervalIntegral.continuous_primitive (fun a b => h.intervalIntegrable a b) 0))

theorem Tests.penalty_monotone (d : Tests) {s a b : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) (hab : a ≤ b) : d.B s a ≤ d.B s b := by
  unfold Tests.B penalty
  have h : Continuous (fun v : ℝ => growth (fun u => 1 - d.penProfile.f u)
      (v / s) - 1) :=
    ((growth_continuous d.penProfile).comp (continuous_id.div_const s)).sub continuous_const
  have hab' : a ^ 2 / 2 ≤ b ^ 2 / 2 := by nlinarith
  have he := intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (μ := volume) 0 (a ^ 2 / 2))
    (h.intervalIntegrable (a ^ 2 / 2) (b ^ 2 / 2))
  rw [← he]
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg hab'
  intro v hv
  exact sub_nonneg.mpr (growth_ge_one d.penProfile
    (div_nonneg ((show 0 ≤ a ^ 2 / 2 by positivity).trans hv.1) hs.le))

theorem Tests.penalty_nonneg (d : Tests) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    0 ≤ d.B s t := by
  have h := d.penalty_monotone hs (le_refl 0) ht
  simpa [Tests.B, penalty] using h

theorem Tests.penalty_zero (d : Tests) {s t : ℝ} (hs : 0 < s)
    (ht : 0 ≤ t) (h : t ≤ Real.sqrt (2 * s)) : d.B s t = 0 := by
  have hsq : t ^ 2 / 2 ≤ s := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 2 * s by positivity), Real.sqrt_nonneg (2 * s)]
  unfold Tests.B penalty
  refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans (by simp)
  intro v hv
  rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ t ^ 2 / 2)] at hv
  have hu : v / s ≤ 1 := (div_le_one hs).mpr (hv.2.trans hsq)
  unfold growth
  have hz : (∫ u in (0 : ℝ)..v / s, (1 - d.penProfile.f u) / u) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans (by simp)
    intro u hu'
    rw [Set.uIcc_of_le (div_nonneg hv.1 hs.le)] at hu'
    simp [d.penProfile.one u (hu'.2.trans hu)]
  simp [hz]

end SigmaModel.Compact

