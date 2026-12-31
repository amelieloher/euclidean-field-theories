module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# YMFlow.Lib.Misc.RL1

Library subject `Misc`: shared declarations and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Output.Compare`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open Finset
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem abs_log_sub_le {x y δ : ℝ} (hy : 0 < y) (hδ : δ ≤ 1 / 2) (h : |x - y| ≤ δ * y) :
    0 < x ∧ |Real.log x - Real.log y| ≤ 2 * δ := by
  have hδ0 : 0 ≤ δ := by
    have := (abs_nonneg _).trans h
    exact nonneg_of_mul_nonneg_left this hy
  have hx : y / 2 ≤ x := by
    have := (_root_.abs_le.1 h).1
    nlinarith
  have hx0 : 0 < x := by linarith
  refine ⟨hx0, _root_.abs_le.2 ⟨?_, ?_⟩⟩
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx0)
    rw [Real.log_div hy.ne' hx0.ne'] at h1
    have h2 : y / x - 1 ≤ 2 * δ := by
      rw [div_sub_one hx0.ne', div_le_iff₀ hx0]
      have := (_root_.abs_le.1 h).1
      nlinarith
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy)
    rw [Real.log_div hx0.ne' hy.ne'] at h1
    have h2 : x / y - 1 ≤ 2 * δ := by
      rw [div_sub_one hy.ne', div_le_iff₀ hy]
      have := (_root_.abs_le.1 h).2
      nlinarith
    linarith

end YMFlow.Lib.Misc
