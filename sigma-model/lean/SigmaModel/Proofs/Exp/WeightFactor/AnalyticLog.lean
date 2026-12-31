module

public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Local analyticity of the logarithm series for matrix weights (L7066–L7078). -/

public section

namespace SigmaModel.WeightFactor

open scoped NNReal ENNReal
open NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
/-- The real logarithm power series converges at least on the open unit ball. -/
theorem one_le_logSeries_radius :
    1 ≤ (logSeries ℝ A).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound (C := 1) (r := 1)
  intro k
  simp only [NNReal.coe_one, one_pow, mul_one, logSeries, norm_smul]
  cases k with
  | zero => simp
  | succ k =>
    have hnorm := ContinuousMultilinearMap.norm_mkPiAlgebraFin_succ_le (𝕜 := ℝ) (A := A) (n := k)
    have hcoef : ‖((-1) ^ (k + 1 + 1) / (↑(k + 1) : ℝ) : ℝ)‖ ≤ 1 := by
      simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_of_nonneg
        (Nat.cast_nonneg _)]
      rw [one_div]
      exact inv_le_one_of_one_le₀ (show (1:ℝ) ≤ (↑(k+1):ℝ) by exact_mod_cast Nat.succ_pos k)
    exact (mul_le_mul hcoef hnorm
      (norm_nonneg (ContinuousMultilinearMap.mkPiAlgebraFin ℝ (k+1) A)) zero_le_one).trans_eq
        (one_mul _)

/-- Smooth functional calculus for (zmapsto\log(1+z)) on the open unit ball. -/
theorem analyticAt_log_one_add (z : A) (hz : ‖z‖ < 1) :
    AnalyticAt ℝ (fun w : A => NormedSpace.log (1+w)) z := by
  have hrad : 0 < (logSeries ℝ A).radius := zero_lt_one.trans_le one_le_logSeries_radius
  have hball : z ∈ Metric.eball (0 : A) (logSeries ℝ A).radius := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hz |>.trans_le
      (by simpa using (one_le_logSeries_radius (A := A)))
  have h := ((logSeries ℝ A).hasFPowerSeriesOnBall hrad).analyticAt_of_mem hball
  have he : (fun w : A => NormedSpace.log (1+w)) = (logSeries ℝ A).sum := by
    funext w
    rw [log_eq_logSeries_sum ℝ]
    simp
  rw [he]
  exact h

end SigmaModel.WeightFactor
