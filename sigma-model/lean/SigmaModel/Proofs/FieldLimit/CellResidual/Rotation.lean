module

public import SigmaModel.Proofs.Mob.Residual.MatrixBounds
public import SigmaModel.Proofs.Loc.Chords.ChartChord

/-! Wedge and Gram estimates for FieldLiftCellResidual, L8014–L8023. -/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace SigmaModel.FieldCellResidual

open MobResidualProof LocChordWindow Bg

/-- A wedge of two vectors in the unit ball has squared skew norm at most one. -/
theorem wedge_norm {n : ℕ} (u V : Amb n) (hu : ‖u‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    soNormSq (Matrix.vecMulVec u V - Matrix.vecMulVec V u) ≤ 1 := by
  have hd (v : Amb n) : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, pow_two]
  have h := dotProduct_comm u.ofLp V.ofLp
  simp only [soNormSq, Matrix.transpose_sub, Matrix.transpose_vecMulVec, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_sub, Matrix.trace_vecMulVec,
    dotProduct_smul, smul_eq_mul, hd, h]
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hV2 : ‖V‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg V]
  have hh := mul_le_mul hu2 hV2 (sq_nonneg ‖V‖) (by norm_num : (0 : ℝ) ≤ 1)
  nlinarith [sq_nonneg (V.ofLp ⬝ᵥ u.ofLp)]

/-- The action of an exterior product on a vector. -/
theorem wedge_apply {n : ℕ} (u V e : Amb n) :
    Matrix.toEuclideanLin (Matrix.vecMulVec u V - Matrix.vecMulVec V u) e =
      ⟪V, e⟫_ℝ • u - ⟪u, e⟫_ℝ • V := by
  apply WithLp.ofLp_injective
  change (Matrix.vecMulVec u.ofLp V.ofLp - Matrix.vecMulVec V.ofLp u.ofLp).mulVec e.ofLp = _
  rw [Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm e.ofLp]
  funext i
  simp [Pi.smul_apply, smul_eq_mul]

/-- Quadratic form of the orthogonal tangent projection. -/
theorem projection_quad_norm {n : ℕ} (e : Sph n) (v : Amb n) :
    ⟪v, Matrix.toEuclideanLin (mobProjection (e : Amb n)) v⟫_ℝ = ‖spinProj e v‖ ^ 2 := by
  rw [proj_norm_sq, ← real_inner_self_eq_norm_sq]
  have he : Matrix.toEuclideanLin (mobProjection (e : Amb n)) v = spinProj e v := by
    apply WithLp.ofLp_injective
    change (mobProjection (e : Amb n)).mulVec v.ofLp = _
    rw [mobProjection, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
    simp only [spinProj, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm v.ofLp]
    funext i
    simp [Pi.smul_apply, smul_eq_mul]
  rw [he, spinProj, inner_sub_right, real_inner_smul_right, real_inner_comm v (e : Amb n)]
  ring

/-- Replacing the wedge applied to the pole by the fixed direction costs a tangential
chord error and a bounded multiple of the Gram discrepancy. -/
theorem wedge_gram_error {n : ℕ} (u V : Amb n) (hu : ‖u‖ = 1) (hV : ‖V‖ ≤ 1)
    (e : Sph n) (G : Matrix (Fin n) (Fin n) ℝ) :
    let w := Matrix.toEuclideanLin (Matrix.vecMulVec u V - Matrix.vecMulVec V u)
      (e : Amb n) - u
    ⟪w, Matrix.toEuclideanLin G w⟫_ℝ ≤
      8 * ‖V - (e : Amb n)‖ + 9 * ‖G - mobProjection (e : Amb n)‖ := by
  intro w
  let E := (e : Amb n)
  let d := ⟪V - E, E⟫_ℝ • u - ⟪u, E⟫_ℝ • (V - E)
  have he : ‖E‖ = 1 := spinNorm e
  have hw : w = d - ⟪u, E⟫_ℝ • E := by
    dsimp [w, d]
    rw [wedge_apply, inner_sub_left, real_inner_self_eq_norm_sq, he]
    simp only [one_pow, sub_smul, one_smul, smul_sub]
    abel
  have hd : ‖d‖ ≤ 2 * ‖V - E‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, mul_one]
    have h1 := abs_real_inner_le_norm (V - E) E
    have h2 := abs_real_inner_le_norm u E
    rw [he, mul_one] at h1
    rw [hu, he, mul_one] at h2
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (V - E))]
  have hp : spinProj e w = spinProj e d := by
    rw [hw, proj_sub]
    have hz : spinProj e (⟪u, E⟫_ℝ • E) = 0 := by
      simp [spinProj, real_inner_smul_right, E]
    rw [hz, sub_zero]
  have hc : ‖V - E‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have hp2 : ‖spinProj e w‖ ^ 2 ≤ 8 * ‖V - E‖ := by
    rw [hp]
    have h := pow_le_pow_left₀ (norm_nonneg _) ((proj_norm e d).trans hd) 2
    nlinarith [mul_nonneg (norm_nonneg (V - E)) (sub_nonneg.mpr hc)]
  have hw3 : ‖w‖ ≤ 3 := by
    have h := rotation_sq_le (Matrix.vecMulVec u V - Matrix.vecMulVec V u) E
    rw [he] at h
    have hA := wedge_norm u V hu.le hV
    have hA' : ‖Matrix.toEuclideanLin (Matrix.vecMulVec u V - Matrix.vecMulVec V u) E‖ ≤ 2 := by
      nlinarith [norm_nonneg
        (Matrix.toEuclideanLin (Matrix.vecMulVec u V - Matrix.vecMulVec V u) E)]
    exact (norm_sub_le _ _).trans (by rw [hu]; linarith)
  have h := (le_abs_self _).trans (gram_error G (mobProjection E) w)
  rw [projection_quad_norm e w] at h
  have h9 : ‖w‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg w]
  linarith [mul_le_mul_of_nonneg_left h9 (norm_nonneg (G - mobProjection E))]

end SigmaModel.FieldCellResidual
