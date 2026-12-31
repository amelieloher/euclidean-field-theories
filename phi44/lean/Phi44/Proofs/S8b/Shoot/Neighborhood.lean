module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

/-! Extending the shooting window to a neighborhood of the retained
interval using the strict inequalities in paper lines 2297 and 2322. -/

namespace Phi44.Proofs

open Set

/-- An open set containing a closed interval with ordered endpoints
contains an open interval extending both endpoints. -/
public theorem shooting_open_neighborhood {a b : ℝ} (hab : a ≤ b) {U : Set ℝ}
    (hU : IsOpen U) (h : Icc a b ⊆ U) :
    ∃ a' b', a' < a ∧ b < b' ∧ Ioo a' b' ⊆ U := by
  obtain ⟨ε, hε, ha⟩ := Metric.isOpen_iff.mp hU a (h ⟨le_rfl, hab⟩)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hU b (h ⟨hab, le_rfl⟩)
  refine ⟨a - ε, b + δ, by linarith only [hε], by linarith only [hδ], fun x hx => ?_⟩
  rcases le_or_gt a x with hax | hax
  · rcases le_or_gt x b with hxb | hxb
    · exact h ⟨hax, hxb⟩
    · apply hb
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxb)]
      linarith only [hx.2]
  · apply ha
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hax)]
    linarith only [hx.1]

end Phi44.Proofs
