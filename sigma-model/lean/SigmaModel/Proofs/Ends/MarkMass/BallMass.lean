module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Uniform mass of balls in a compact space

General tool for u.cpt.mark-mass (P2:L1708, L1750–1753): a measure that charges every
nonempty open set gives balls of a fixed radius a mass bounded below uniformly in the centre.
-/

public section

open MeasureTheory Metric
open scoped ENNReal

namespace SigmaModel

/-- In a compact pseudometric space, a measure positive on nonempty open sets gives all balls
of a fixed positive radius at least a fixed positive mass. No invariance is used. -/
theorem CompactBallMass.exists_pos_le_measure_ball {Y : Type*} [PseudoMetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] (μ : Measure Y) [μ.IsOpenPosMeasure] {ε : ℝ}
    (hε : 0 < ε) : ∃ m : ℝ≥0∞, 0 < m ∧ ∀ y : Y, m ≤ μ (ball y ε) := by
  obtain ⟨t, _, ht, hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_univ (X := Y)) (half_pos hε)
  refine ⟨ht.toFinset.inf fun c => μ (ball c (ε / 2)), ?_, fun y => ?_⟩
  · rw [Finset.lt_inf_iff ENNReal.zero_lt_top]
    exact fun c _ => measure_ball_pos μ c (half_pos hε)
  · obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 (hcover (Set.mem_univ y))
    refine (Finset.inf_le (ht.mem_toFinset.2 hc)).trans (measure_mono (ball_subset_ball' ?_))
    rw [mem_ball, dist_comm] at hyc
    linarith

end SigmaModel
