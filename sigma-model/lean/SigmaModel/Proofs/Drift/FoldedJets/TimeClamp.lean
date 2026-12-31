module

public import SigmaModel.Proofs.Drift.FoldedJets.CutoffLimit

/-!
# A smooth time restriction for the local conditional precision, L2219–2229.
-/

public section

namespace SigmaModel.DriftFoldedJets

open Filter Set
open scoped Topology

noncomputable section

def timeClamp (δ : ℝ) (t : ℝ) : ℝ :=
  t * (unitBump : ContDiffBump (0:ℝ)) ((4/δ)*t)

theorem time_clamp_smooth (δ : ℝ) {r : ℕ∞} :
    ContDiff ℝ r (timeClamp δ) := by
  unfold timeClamp
  exact contDiff_id.mul ((ContDiffBump.contDiff _).comp (by fun_prop))

theorem time_clamp_bound {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |timeClamp δ t| < δ := by
  unfold timeClamp
  by_cases ht : |t| < δ/2
  · rw [abs_mul, abs_of_nonneg (ContDiffBump.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg t) (ContDiffBump.le_one _)).trans_lt
      (ht.trans (by linarith))
  · have he : (unitBump : ContDiffBump (0:ℝ)) ((4/δ)*t) = 0 := by
      apply ContDiffBump.zero_of_le_dist
      simp only [unitBump, dist_zero_right, Real.norm_eq_abs, abs_mul,
        abs_of_pos (show 0 < 4/δ by positivity)]
      have ht' : δ/2 ≤ |t| := le_of_not_gt ht
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith
    rw [he,mul_zero,abs_zero]
    exact hδ

theorem time_clamp_germ {δ : ℝ} (hδ : 0 < δ) :
    timeClamp δ =ᶠ[𝓝 0] id := by
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0 < δ/4 by positivity)] with t ht
  have he : (unitBump : ContDiffBump (0:ℝ)) ((4/δ)*t) = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    simp only [unitBump, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_mul, abs_of_pos (show 0 < 4/δ by positivity)]
    have h : |t| < δ/4 := by simpa [Metric.mem_ball,Real.dist_eq] using ht
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ]
    linarith
  simp [timeClamp, he]

end

end SigmaModel.DriftFoldedJets
