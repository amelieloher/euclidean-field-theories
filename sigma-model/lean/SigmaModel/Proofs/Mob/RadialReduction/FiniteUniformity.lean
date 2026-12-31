module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Uniform thresholds over finitely many ranks and radii
L5194 and L5220. A bound depending on a tensor rank and an integral multiplier
can be chosen uniformly over their finite range.
-/

public section

namespace SigmaModel.MobRadialReduction

/-- Choose a common larger constant for finitely many positive constants. -/
theorem finite_upper_bound {I : Type*} [Fintype I] (c : I → ℝ) :
    ∃ C > (0:ℝ), ∀ i, c i ≤ C := by
  classical
  refine ⟨1+∑ i, |c i|, by positivity,fun i => ?_⟩
  exact (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (c j))
    (Finset.mem_univ i)).trans (by linarith))

end SigmaModel.MobRadialReduction
