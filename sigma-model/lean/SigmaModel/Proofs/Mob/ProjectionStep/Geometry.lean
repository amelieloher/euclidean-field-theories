module

public import SigmaModel.Defs.Mob.Direction
public import SigmaModel.Proofs.Loc.Chords.ChartChord

/-! Projected second moments and pointwise losses for MobProjectionStep,
L5313–L5322. -/

public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace SigmaModel.MobProjectionStepTools

private theorem dot_inner {n : ℕ} (u v : Amb n) :
    (u : Fin n → ℝ) ⬝ᵥ (v : Fin n → ℝ) = inner ℝ u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

theorem projection_apply {n : ℕ} (e : Sph n) (w : Amb n) :
    Matrix.toEuclideanLin (mobProjection (e : Amb n)) w = Bg.spinProj (e : Amb n) w := by
  change WithLp.toLp 2 (mobProjection (e : Amb n) *ᵥ (w : Fin n → ℝ)) = _
  simp only [mobProjection, Bg.spinProj, sub_mulVec, one_mulVec, vecMulVec_mulVec,
    dot_inner, op_smul_eq_smul, WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_ofLp]

/-- The loss of squared length under the child projection is bounded by the chord squared. -/
theorem projection_loss {n : ℕ} (e v : Sph n) (w : Amb n)
    (hw : ‖w‖ = 1) (he : inner ℝ (e : Amb n) w = 0) :
    let Q := Matrix.toEuclideanLin (mobProjection (v : Amb n)) w
    ‖Q‖ ^ 2 = 1 - (inner ℝ (v : Amb n) w) ^ 2 ∧
      0 ≤ 1 - ‖Q‖ ^ 2 ∧ 1 - ‖Q‖ ^ 2 ≤ ‖(v : Amb n) - (e : Amb n)‖ ^ 2 := by
  intro Q
  have hQ : ‖Q‖ ^ 2 = 1 - (inner ℝ (v : Amb n) w) ^ 2 := by
    rw [show Q = Bg.spinProj (v : Amb n) w from projection_apply v w,
      LocChordWindow.proj_norm_sq, hw, one_pow]
  have h := abs_real_inner_le_norm ((v : Amb n) - (e : Amb n)) w
  rw [inner_sub_left, he, sub_zero, hw, mul_one] at h
  refine ⟨hQ, by rw [hQ]; nlinarith [sq_nonneg (inner ℝ (v : Amb n) w)], ?_⟩
  rw [hQ, sub_sub_cancel]
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

private noncomputable def quad {n : ℕ} (w : Amb n) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun T := (w : Fin n → ℝ) ⬝ᵥ (T *ᵥ w)
  map_add' T U := by simp [add_mulVec, dotProduct_add]
  map_smul' c T := by simp [smul_mulVec, dotProduct_smul]

private theorem quad_bound {n : ℕ} (w : Amb n) (hw : ‖w‖ = 1)
    (T : Matrix (Fin n) (Fin n) ℝ) : |quad w T| ≤ ‖T‖ := by
  have h := abs_real_inner_le_norm w (Matrix.toEuclideanLin T w)
  rw [← dot_inner, hw, one_mul] at h
  have h' := Matrix.l2_opNorm_mulVec T w
  rw [hw, mul_one] at h'
  exact h.trans h'

private theorem quad_rank {n : ℕ} (e v : Sph n) (w : Amb n)
    (he : inner ℝ (e : Amb n) w = 0) :
    quad w (mobProjection (e : Amb n) * vecMulVec (v : Amb n) (v : Amb n) *
      mobProjection (e : Amb n)) = (inner ℝ (v : Amb n) w) ^ 2 := by
  let P := mobProjection (e : Amb n)
  have hP : P.transpose = P := by simp [P, mobProjection, transpose_sub, transpose_vecMulVec]
  have hPw : P *ᵥ (w : Fin n → ℝ) = (w : Fin n → ℝ) := by
    simp [P, mobProjection, sub_mulVec, vecMulVec_mulVec, dot_inner, he]
  have hwP : (w : Fin n → ℝ) ᵥ* P = (w : Fin n → ℝ) := by
    rw [← mulVec_transpose, hP, hPw]
  change (w : Fin n → ℝ) ⬝ᵥ ((P * vecMulVec (v : Amb n) (v : Amb n) * P) *ᵥ w) = _
  rw [← mulVec_mulVec, hPw, ← mulVec_mulVec, dotProduct_mulVec, hwP,
    vecMulVec_mulVec, dotProduct_smul, op_smul_eq_smul, smul_eq_mul, dot_inner, dot_inner,
    real_inner_comm w (v : Amb n), pow_two]

/-- The error of the averaged squared length is bounded by the operator norm of the
projected second-moment error. -/
theorem mean_projection_error {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : Sph n) (v : ι → Sph n) (w : Amb n) (hw : ‖w‖ = 1)
    (he : inner ℝ (e : Amb n) w = 0) (s : ℝ) :
    let P := mobProjection (e : Amb n)
    let M := (Fintype.card ι : ℝ)⁻¹ • ∑ d, vecMulVec (v d : Amb n) (v d : Amb n)
    let Q := fun d => Matrix.toEuclideanLin (mobProjection (v d : Amb n)) w
    |(Fintype.card ι : ℝ)⁻¹ * (∑ d, ‖Q d‖ ^ 2) - (1 - s)| ≤ ‖P * M * P - s • P‖ := by
  intro P M Q
  have hPw : P *ᵥ (w : Fin n → ℝ) = (w : Fin n → ℝ) := by
    simp [P, mobProjection, sub_mulVec, vecMulVec_mulVec, dot_inner, he]
  have hqP : quad w P = 1 := by
    change (w : Fin n → ℝ) ⬝ᵥ (P *ᵥ w) = 1
    rw [hPw, dot_inner, real_inner_self_eq_norm_sq, hw, one_pow]
  have hMean : quad w (P * M * P) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ d, (inner ℝ (v d : Amb n) w) ^ 2 := by
    simp only [P, M, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_sum, sum_mul,
      map_smul, map_sum, quad_rank e _ w he, smul_eq_mul]
  have hb := quad_bound w hw (P * M * P - s • P)
  rw [map_sub, hMean, map_smul, hqP, smul_eq_mul, mul_one] at hb
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hQ (d : ι) : ‖Q d‖ ^ 2 = 1 - (inner ℝ (v d : Amb n) w) ^ 2 :=
    (projection_loss e (v d) w hw he).1
  simp only [hQ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, mul_sub, inv_mul_cancel₀ hc]
  rw [show 1 - (Fintype.card ι : ℝ)⁻¹ * (∑ d, inner ℝ (v d : Amb n) w ^ 2) -
    (1 - s) = -((Fintype.card ι : ℝ)⁻¹ * (∑ d, inner ℝ (v d : Amb n) w ^ 2) - s) by ring,
    abs_neg]
  exact hb

end SigmaModel.MobProjectionStepTools
