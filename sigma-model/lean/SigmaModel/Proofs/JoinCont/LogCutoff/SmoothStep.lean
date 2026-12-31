module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Bounded derivative of the smooth step, a general fact for `JoinContLogCutoff`
(P2:L4158–4219)
-/

public section

open Filter Topology

namespace SigmaModel.JoinContLogCutoff

/-- The derivative of `Real.smoothTransition` is bounded on the line. -/
theorem exists_deriv_smoothTransition_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ u, |deriv Real.smoothTransition u| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 1, lt_max_of_lt_right one_pos, fun u => ?_⟩
  by_cases h : u ∈ Set.Icc (0 : ℝ) 1
  · exact (hM u h).trans (le_max_left _ _)
  have h0 : deriv Real.smoothTransition u = 0 := by
    rcases not_and_or.mp h with h | h
    · have he : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
        (eventually_lt_nhds (not_le.mp h)).mono fun y hy =>
          Real.smoothTransition.zero_of_nonpos hy.le
      rw [he.deriv_eq, deriv_const]
    · have he : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (1 : ℝ) :=
        (eventually_gt_nhds (not_le.mp h)).mono fun y hy =>
          Real.smoothTransition.one_of_one_le hy.le
      rw [he.deriv_eq, deriv_const]
  rw [h0, abs_zero]
  exact zero_le_one.trans (le_max_right _ _)

end SigmaModel.JoinContLogCutoff
