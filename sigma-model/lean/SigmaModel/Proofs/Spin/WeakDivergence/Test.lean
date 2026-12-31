module

public import SigmaModel.Defs.Spin.Divergence
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Scalar power test for the weak identity (L3597–L3602)
-/

public section

open MeasureTheory
open scoped ENNReal Topology

namespace SigmaModel.SpinWeakDivergenceProof

/-- The derivative of the signed power used in the scalar adjoint test. -/
theorem signed_power_derivative {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun x : ℝ => x * |x| ^ (p - 2)) ((p - 1) * |x| ^ (p - 2)) x := by
  rcases eq_or_lt_of_le hp with rfl | hp
  · norm_num [Real.rpow_zero]
    exact hasDerivAt_id x
  by_cases hx : x = 0
  · subst x
    have ht : 0 < p - 2 := sub_pos.mpr hp
    simp only [abs_zero, Real.zero_rpow ht.ne', mul_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have hlim : Filter.Tendsto (fun y : ℝ => |y| ^ (p - 2))
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const ht.le).comp continuous_abs
      have hc' : ContinuousWithinAt (fun y : ℝ => |y| ^ (p - 2)) {0}ᶜ 0 :=
        hc.continuousAt.continuousWithinAt
      unfold ContinuousWithinAt at hc'
      simpa [Real.zero_rpow ht.ne'] using hc'
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ 0 := hy
    simp [slope, hy']
  · have ha : 0 < |x| := abs_pos.mpr hx
    have hpow := (Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl ha.ne')).comp x
      (hasDerivAt_abs hx)
    have h := (hasDerivAt_id x).mul hpow
    change HasDerivAt (fun x : ℝ => x * |x| ^ (p - 2))
      (1 * |x| ^ (p - 2) + x * ((p - 2) * |x| ^ (p - 2 - 1) *
        (SignType.sign x : ℝ))) x at h
    have he : |x| ^ (p - 2 - 1) * |x| = |x| ^ (p - 2) := by
      calc
        _ = |x| ^ (p - 2 - 1) * |x| ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add ha]; congr 1; ring
    have hs : x * (SignType.sign x : ℝ) = |x| := by
      rcases lt_or_gt_of_ne hx with hn | hp'
      · simp [abs_of_neg hn, sign_neg hn]
      · simp [abs_of_pos hp', sign_pos hp']
    convert h using 1
    calc
      _ = |x| ^ (p - 2) + (p - 2) * (|x| ^ (p - 2 - 1) * |x|) := by rw [he]; ring
      _ = _ := by rw [← hs]; ring

/-- The signed power is C¹ for every real exponent p≥2. -/
theorem signed_power_contDiff {p : ℝ} (hp : 2 ≤ p) :
    ContDiff ℝ 1 (fun x : ℝ => x * |x| ^ (p - 2)) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (signed_power_derivative hp x).differentiableAt, ?_⟩
  have he : deriv (fun x : ℝ => x * |x| ^ (p - 2)) =
      fun x => (p - 1) * |x| ^ (p - 2) := funext fun x => (signed_power_derivative hp x).deriv
  rw [he]
  exact continuous_const.mul ((Real.continuous_rpow_const (by linarith)).comp continuous_abs)

end SigmaModel.SpinWeakDivergenceProof
