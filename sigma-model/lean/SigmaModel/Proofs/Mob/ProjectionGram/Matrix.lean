module

public import SigmaModel.Defs.Mob.Projection
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Projection algebra for normalized spin means, L5313–L5333. -/

public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace SigmaModel.MobProjectionGramAux

theorem meanDir_norm_cases {ι : Type*} {n : ℕ} (q : Config ι n) (S : Finset ι) :
    meanDir q S = 0 ∨ ‖meanDir q S‖ = 1 := by
  unfold meanDir
  by_cases h : (∑ x ∈ S, (q x : Amb n)) = 0
  · simp [h]
  · right
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

private theorem dot_inner {n : ℕ} (u v : Amb n) :
    (u : Fin n → ℝ) ⬝ᵥ (v : Fin n → ℝ) = inner ℝ u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

theorem projection_apply {n : ℕ} (e v : Amb n) :
    toEuclideanLin (mobProjection e) v = v - inner ℝ e v • e := by
  change WithLp.toLp 2 (mobProjection e *ᵥ (v : Fin n → ℝ)) = _
  simp only [mobProjection, sub_mulVec, one_mulVec, vecMulVec_mulVec, dot_inner,
    op_smul_eq_smul, WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_ofLp]

theorem projection_norm {n : ℕ} (e : Amb n) (he : ‖e‖ ≤ 1) :
    ‖mobProjection e‖ ≤ 1 := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖toEuclideanLin (mobProjection e) v‖ ≤ 1 * ‖v‖
  rw [projection_apply, one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_comm v e]
  have h : ‖e‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg e]
  nlinarith only [mul_nonneg (sq_nonneg (inner ℝ v e)) (sub_nonneg.mpr h),
    sq_nonneg (inner ℝ v e)]

theorem projection_symm {n : ℕ} (e : Amb n) :
    (mobProjection e).transpose = mobProjection e := by
  simp [mobProjection, transpose_vecMulVec]

theorem projection_sq {n : ℕ} (e : Amb n) (he : e = 0 ∨ ‖e‖ = 1) :
    mobProjection e * mobProjection e = mobProjection e := by
  rcases he with rfl | he
  · simp [mobProjection]
  have hp : mobProjection e *ᵥ (e : Fin n → ℝ) = 0 := by
    simp [mobProjection, sub_mulVec, vecMulVec_mulVec, dot_inner, he]
  have h : (e : Fin n → ℝ) ᵥ* mobProjection e = mobProjection e *ᵥ e := by
    rw [← vecMul_transpose, projection_symm]
  change (1 - vecMulVec e e) * mobProjection e = mobProjection e
  rw [sub_mul, one_mul, vecMulVec_mul, h, hp]
  simp

end SigmaModel.MobProjectionGramAux
