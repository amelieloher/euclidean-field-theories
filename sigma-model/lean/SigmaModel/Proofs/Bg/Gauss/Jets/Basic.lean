module

public import SigmaModel.Statements.Bg.Gauss.JetNorm

/-!
# Basic factorial jet estimates

The value term and nonnegativity used in the jet norm at L1074–L1078, and the
addition bound for merging terms at L6959.
-/

public section

namespace SigmaModel.Bg

theorem JetNormNonneg.proof : JetNormNonneg.Stmt := by
  intro V W _ _ _ _ r f x
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem JetNormZero.proof : JetNormZero.Stmt := by
  intro V W _ _ _ _ f x
  simp [jetNorm, jetNormOver]

theorem JetNormAdd.proof : JetNormAdd.Stmt := by
  intro V W _ _ _ _ r f g x hf hg
  dsimp only [jetNorm, jetNormOver]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjr' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hjr
  change (j.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ j (f + g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.of_le hjr') (hg.of_le hjr'), ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

end SigmaModel.Bg
