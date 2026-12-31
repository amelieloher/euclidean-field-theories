module

public import SigmaModel.Statements.Cluster.Profile
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

/-!
# Smooth radial cutoff

`ScreenCutoff`, x.s1415.profile, L5856.

-/

public section

namespace SigmaModel

theorem ScreenCutoff.proof : ScreenCutoff.Stmt := by
  refine ⟨fun x => Real.smoothTransition ((4 - ‖x‖ ^ 2) / 3), ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 3)
  · intro x y h; simp only [h]
  · intro x h
    exact Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by norm_num)]; nlinarith [norm_nonneg x])
  · intro x h
    exact Real.smoothTransition.zero_of_nonpos (by
      apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num); nlinarith)

end SigmaModel
