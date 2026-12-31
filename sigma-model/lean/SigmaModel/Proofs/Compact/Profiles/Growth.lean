module

public import SigmaModel.Proofs.Compact.Profiles.Primitive
public import SigmaModel.Defs.Compact.Tests
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Growth profile of CompactPenaltyProfile (P2:L895–897, L1130). -/

public section

open MeasureTheory Set Filter
namespace SigmaModel.CompactProfiles
open Compact

private theorem integrand_smooth (f : PassProfile 1 2) :
    ContDiff ℝ (↑(⊤ : ENat)) (fun v => (1 - f.f v) / v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases hv : v = 0
  · subst v
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    simp [f.one x hx.le]
  · exact (contDiffAt_const.sub f.smooth.contDiffAt).div contDiffAt_id hv

theorem growth_smooth (f : PassProfile 1 2) :
    ContDiff ℝ (↑(⊤ : ENat)) (growth (fun v => 1 - f.f v)) := by
  have hs := primitive_smoothOn isOpen_univ ordConnected_univ
    (integrand_smooth f).contDiffOn (a := 0) (mem_univ _)
  exact (contDiff_const.mul (contDiffOn_univ.mp hs)).exp

theorem growth_deriv (f : PassProfile 1 2) (u : ℝ) :
    deriv (growth (fun v => 1 - f.f v)) u =
      growth (fun v => 1 - f.f v) u * (1 / 4 * ((1 - f.f u) / u)) := by
  have hd := primitive_hasDerivAt isOpen_univ ordConnected_univ
    (integrand_smooth f).continuous.continuousOn (a := 0) (x := u)
    (mem_univ _) (mem_univ _)
  exact ((hd.const_mul (1 / 4)).exp).deriv

theorem growth_one (f : PassProfile 1 2) {u : ℝ} (hu : u ≤ 1) :
    growth (fun v => 1 - f.f v) u = 1 := by
  unfold growth
  have he : (∫ v in (0 : ℝ)..u, (1 - f.f v) / v) = 0 := by
    calc
      _ = ∫ v in (0 : ℝ)..u, (0 : ℝ) := ?_
      _ = 0 := intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr
    intro v hv
    have hv' : v ≤ 1 := hv.2.trans (max_le (by norm_num) hu)
    simp [f.one v hv']
  simp [he]

theorem growth_deriv_bounds (f : PassProfile 1 2) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u * deriv (growth (fun v => 1 - f.f v)) u ∧
      u * deriv (growth (fun v => 1 - f.f v)) u ≤
        growth (fun v => 1 - f.f v) u / 4 := by
  have hpos : 0 < growth (fun v => 1 - f.f v) u := Real.exp_pos _
  rcases hu.eq_or_lt with rfl | hu
  · simp only [zero_mul, le_refl, true_and]
    positivity
  rw [growth_deriv]
  have he : u * (growth (fun v => 1 - f.f v) u * (1 / 4 * ((1 - f.f u) / u))) =
      growth (fun v => 1 - f.f v) u / 4 * (1 - f.f u) := by
    field_simp
  have hf := f.bounds u
  rw [he]
  constructor
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr hf.2)
  · exact mul_le_of_le_one_right (by positivity) (by linarith [hf.1])

theorem growth_monotone (f : PassProfile 1 2) :
    MonotoneOn (growth (fun v => 1 - f.f v)) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (growth_smooth f).continuous.continuousOn
    ((growth_smooth f).differentiable (by simp)).differentiableOn
  intro u hu
  have hu' : 0 < u := by simpa using hu
  exact nonneg_of_mul_nonneg_right (growth_deriv_bounds f hu'.le).1 hu'

theorem growth_ge_one (f : PassProfile 1 2) {u : ℝ} (hu : 0 ≤ u) :
    1 ≤ growth (fun v => 1 - f.f v) u := by
  calc
    1 = growth (fun v => 1 - f.f v) 0 := (growth_one f (by norm_num)).symm
    _ ≤ _ := growth_monotone f (show (0 : ℝ) ∈ Ici 0 by simp) hu hu

theorem growth_power (f : PassProfile 1 2) {u : ℝ} (hu : 2 ≤ u) :
    growth (fun v => 1 - f.f v) u =
      (growth (fun v => 1 - f.f v) 2 / (2 : ℝ) ^ (1 / 4 : ℝ)) *
        u ^ (1 / 4 : ℝ) := by
  let g := fun v => (1 - f.f v) / v
  have hs := (integrand_smooth f).continuous
  have he : (∫ v in (2 : ℝ)..u, g v) = Real.log (u / 2) := by
    rw [← integral_inv_of_pos (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < u)]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hu] at hv
    simp [g, f.zero v hv.1, one_div]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hs.intervalIntegrable (μ := volume) 0 2) (hs.intervalIntegrable 2 u)
  change (∫ v in (0 : ℝ)..2, g v) + (∫ v in (2 : ℝ)..u, g v) =
    ∫ v in (0 : ℝ)..u, g v at hadd
  unfold growth
  change Real.exp (1 / 4 * (∫ v in (0 : ℝ)..u, g v)) =
    Real.exp (1 / 4 * (∫ v in (0 : ℝ)..2, g v)) / (2 : ℝ) ^ (1 / 4 : ℝ) *
      u ^ (1 / 4 : ℝ)
  rw [← hadd, he, mul_add, Real.exp_add, mul_comm (1 / 4) (Real.log (u / 2)),
    ← Real.rpow_def_of_pos (by linarith : 0 < u / 2), Real.div_rpow (by linarith) (by norm_num)]
  ring

end SigmaModel.CompactProfiles

