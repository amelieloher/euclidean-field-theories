module

public import SigmaModel.Defs.Mob.Direction
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Euclidean Gram and rotation bounds used in L5366–L5371. -/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace SigmaModel.MobResidualProof

/-- The squared Frobenius norm bounds the squared Euclidean action of a real matrix. -/
theorem rotation_sq_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Amb n) :
    ‖Matrix.toEuclideanLin A v‖ ^ 2 ≤ 2 * soNormSq A * ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  change (∑ i, (A.mulVec v.ofLp i) ^ 2) ≤ _
  calc
    _ ≤ ∑ i, (∑ j, A i j ^ 2) * ∑ j, v j ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
      rw [← Finset.sum_mul, soNormSq, Matrix.trace_mul_comm]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
      ring

/-- A skew matrix has zero quadratic form. -/
theorem skew_inner_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (v : Amb n) :
    ⟪v, Matrix.toEuclideanLin A v⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change A.mulVec v.ofLp ⬝ᵥ v.ofLp = 0
  have h := Matrix.dotProduct_transpose_mulVec A v.ofLp v.ofLp
  rw [hA, Matrix.neg_mulVec, dotProduct_neg] at h
  rw [dotProduct_comm (A.mulVec v.ofLp) v.ofLp]
  linarith

/-- Quadratic form of a Gram matrix in terms of the column pairings. -/
theorem gram_quad {n : ℕ} {ι : Type} [Fintype ι] (J : Matrix (Fin n) ι ℝ)
    (a : ℝ) (ha : 0 ≤ a) (v : Amb n) :
    ⟪v, Matrix.toEuclideanLin ((Real.sqrt a • J.transpose).transpose *
      (Real.sqrt a • J.transpose)) v⟫_ℝ =
      a * ∑ b : ι, (∑ i, v i * J i b) ^ 2 := by
  classical
  let M := Real.sqrt a • J.transpose
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (M.transpose * M).mulVec v.ofLp ⬝ᵥ v.ofLp = _
  rw [dotProduct_comm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  change (M.mulVec v.ofLp) ⬝ᵥ (M.mulVec v.ofLp) = _
  rw [dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have h : M.mulVec v.ofLp b = Real.sqrt a * ∑ i, v i * J i b := by
    change (∑ i, (Real.sqrt a * J i b) * v i) = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, ← sq, mul_pow, Real.sq_sqrt ha]

/-- The tangent projection quadratic form on a vector perpendicular to the pole. -/
theorem projection_quad {n : ℕ} (e v : Amb n) (hv : ⟪e, v⟫_ℝ = 0) :
    ⟪v, Matrix.toEuclideanLin (mobProjection e) v⟫_ℝ = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hv
  have he : (mobProjection e).mulVec v.ofLp = v.ofLp := by
    rw [mobProjection, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
      dotProduct_comm e.ofLp v.ofLp, hv]
    simp
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (mobProjection e).mulVec v.ofLp ⬝ᵥ v.ofLp = _
  rw [he]
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
    real_inner_self_eq_norm_sq v

/-- Error in a quadratic form is bounded by the operator norm of the matrix error. -/
theorem gram_error {n : ℕ} (G P : Matrix (Fin n) (Fin n) ℝ) (v : Amb n) :
    |⟪v, Matrix.toEuclideanLin G v⟫_ℝ - ⟪v, Matrix.toEuclideanLin P v⟫_ℝ| ≤
      ‖G - P‖ * ‖v‖ ^ 2 := by
  rw [← inner_sub_right, ← LinearMap.sub_apply, ← map_sub]
  calc
    _ ≤ ‖v‖ * ‖Matrix.toEuclideanLin (G - P) v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖G - P‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((G - P).l2_opNorm_mulVec v) (norm_nonneg _)
    _ = _ := by ring

end SigmaModel.MobResidualProof
