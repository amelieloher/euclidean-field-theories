module

public import SigmaModel.Statements.Mob.Projection

/-!
# Counting identity for the direction Gram

MobGramBlocks, L5345–L5347.
-/

public section

namespace SigmaModel

theorem MobGramBlocks.proof : MobGramBlocks.Stmt := by
  classical
  intro n ι _ _ t ht y q
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  ext i j
  simp only [mobGram, mobDirectionAdjoint, mobJacobianBlock, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hs := Real.sq_sqrt ht
  have hs' := Real.sq_sqrt (show 0 ≤ t * (Fintype.card ι : ℝ) by positivity)
  calc
    _ = (t * (Fintype.card ι : ℝ)) *
        (mobJacobian y q i (x, k) * mobJacobian y q j (x, k)) := by
      linear_combination
        (mobJacobian y q i (x, k) * mobJacobian y q j (x, k)) * hs'
    _ = _ := by
      field_simp
      linear_combination
        -(mobJacobian y q i (x, k) * mobJacobian y q j (x, k)) * hs

end SigmaModel
