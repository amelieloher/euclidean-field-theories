module

public import SigmaModel.Statements.Count.Rotation
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A bump for CountSlope (L328, L7043–L7050).
-/

public section

namespace SigmaModel

/-- A bump of Definition 2.1 exists (L328). -/
theorem exists_isBump : ∃ φ : ℝ → ℝ, IsBump φ := by
  let f : ContDiffBump (0 : ℝ) := ⟨0.12, 0.14, by norm_num, by norm_num⟩
  refine ⟨f, f.contDiff, fun x => by simpa using f.sub x, fun x => f.nonneg,
    ?_, ?_⟩
  · intro x hx
    exact f.zero_of_le_dist (by simpa [Real.dist_eq] using hx.le)
  · intro x hx
    exact f.pos_of_mem_ball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      change |x| < 0.14
      linarith [show (0.1 : ℝ) < 0.14 by norm_num])

end SigmaModel
