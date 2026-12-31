module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Uniform smallness on a bounded scaled chart, L2219–2236.
-/

public section

namespace SigmaModel.DriftFoldedJets

open Filter Set
open scoped Topology

theorem compact_scale_small {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : ℝ × E → W) (hF : Continuous F) (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ w : E, ‖w‖ ≤ R → ‖t • F (t,w)‖ < ε := by
  let K := Metric.closedBall (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : E) R
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:ℝ) 1).prod
    (isCompact_closedBall (0:E) R)).exists_bound_of_continuousOn hF.continuousOn
  have hpos : 0 < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ < ε / max 1 M :=
    continuous_norm.continuousAt.eventually_lt_const (by simp [div_pos hε hpos])
  filter_upwards [hnear, Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with t ht ht' w hw
  have hm : ‖F (t,w)‖ ≤ max 1 M :=
    (hM (t,w) ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using
      (Metric.mem_ball.mp ht').le, by simpa [Metric.mem_closedBall,dist_zero_right] using hw⟩).trans
      (le_max_right _ _)
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left hm (norm_nonneg t)).trans_lt
    ((lt_div_iff₀ hpos).mp ht)

end SigmaModel.DriftFoldedJets
