module

public import SigmaModel.Defs.Step.DiskSplit
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! A local absolute majorant from holomorphy and uniform finite-sum bounds (L7030). -/

public section

namespace SigmaModel

open Complex MeasureTheory Set Metric

/-- Uniform absolute finite-sum bounds on a disk give a common summable majorant on
its concentric half disk. -/
theorem DiskMajorized.of_holomorphic_sum_bound {ι : Type} {f : ι → ℂ → ℂ}
    {a : ℂ} {R B : ℝ} (hR : 0 < R)
    (hf : ∀ i, DifferentiableOn ℂ (f i) (closedBall a R))
    (hB : ∀ z ∈ closedBall a R, ∀ S : Finset ι, ∑ i ∈ S, ‖f i z‖ ≤ B) :
    DiskMajorized (ball a (R / 2)) f := by
  classical
  let g (i : ι) (t : ℝ) := ‖f i (circleMap a R t)‖
  have hc (i : ι) : Continuous (g i) := by
    apply Continuous.norm
    exact (hf i).continuousOn.comp_continuous (by fun_prop) (fun t =>
      sphere_subset_closedBall (circleMap_mem_sphere a hR.le t))
  let N (i : ι) := (∫ t in (0 : ℝ)..2 * Real.pi, g i t) / Real.pi
  have hpi := Real.pi_pos
  have h0 (i : ι) : 0 ≤ N i := by
    apply div_nonneg _ hpi.le
    exact intervalIntegral.integral_nonneg (by positivity) (fun _ _ => norm_nonneg _)
  refine ⟨N, summable_of_sum_le h0 (c := 2 * B) ?_, ?_⟩
  · intro S
    rw [← Finset.sum_div]
    change (∑ i ∈ S, ∫ t in (0 : ℝ)..2 * Real.pi, g i t) / Real.pi ≤ _
    rw [← intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable ..)]
    apply (div_le_iff₀ hpi).mpr
    calc
      _ ≤ ∫ _ in (0 : ℝ)..2 * Real.pi, B := by
        apply intervalIntegral.integral_mono_on (by positivity)
          ((continuous_finsetSum S fun i _ => hc i).intervalIntegrable ..)
          (continuous_const.intervalIntegrable ..)
        intro t _
        exact hB _ (sphere_subset_closedBall (circleMap_mem_sphere a hR.le t)) S
      _ = _ := by simp; ring
  · intro i z hz
    have hz' : z ∈ ball a R := ball_subset_ball (by linarith) hz
    have hC := (hf i).circleIntegral_sub_inv_smul hz'
    have hCnorm := congrArg norm hC
    rw [circleIntegral, norm_smul, norm_mul, norm_mul, norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi] at hCnorm
    apply (le_div_iff₀ hpi).mpr
    have hi : ‖∫ t in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap a R) t • ((circleMap a R t - z)⁻¹ • f i (circleMap a R t))‖ ≤
        ∫ t in (0 : ℝ)..2 * Real.pi, 2 * g i t := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by positivity)
        (Filter.Eventually.of_forall fun t _ => ?_)
        (((hc i).const_mul 2).intervalIntegrable ..)
      have hdist : R / 2 ≤ ‖circleMap a R t - z‖ := by
        have ht := circleMap_mem_sphere a hR.le t
        rw [mem_sphere, dist_eq_norm] at ht
        have hz' := mem_ball.mp hz
        rw [dist_eq_norm] at hz'
        have ht' := norm_sub_le (circleMap a R t - z) (a - z)
        rw [show circleMap a R t - z - (a - z) = circleMap a R t - a by ring,
          norm_sub_rev a z, ht] at ht'
        linarith
      rw [deriv_circleMap, norm_smul, norm_smul, norm_mul, norm_I, mul_one,
        norm_circleMap_zero, abs_of_pos hR, norm_inv]
      have hle : R * ‖circleMap a R t - z‖⁻¹ ≤ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < ‖circleMap a R t - z‖)]
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hi
    change ‖f i z‖ * Real.pi ≤ _
    linarith

end SigmaModel
