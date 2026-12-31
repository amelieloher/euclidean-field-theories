module

public import YMFlow.M456.Statements.Common
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# l.localmatrix: the norm of a block through its bilinear form

A square matrix on the orthonormal basis `lieBasis` of the Lie algebra whose entries are the values of a
bilinear form `Bf` on the basis vectors has `matOpNorm ≤ K` if `|Bf(Y,Y')| ≤ K` for `|Y|, |Y'| ≤ 1`
(`matOpNorm_le_of_bilin`), and conversely `|Bf(Y,Y')| ≤ matOpNorm · |Y| |Y'|` (`abs_bilin_le`).
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.LocalMatrix

open YMFlow

variable {N : ℕ}

theorem bilin_repr (Bf : Lie N →ₗ[ℝ] Lie N →ₗ[ℝ] ℝ) {M : Matrix (LieIdx N) (LieIdx N) ℝ}
    (hM : ∀ a b, M a b = Bf (lieBasis N a) (lieBasis N b)) (x y : EuclideanSpace ℝ (LieIdx N)) :
    Bf ((lieBasis N).repr.symm x) ((lieBasis N).repr.symm y) =
      inner ℝ x (Matrix.toEuclideanCLM (n := LieIdx N) (𝕜 := ℝ) M y) := by
  rw [Matrix.inner_toEuclideanCLM, ← (lieBasis N).sum_repr_symm, ← (lieBasis N).sum_repr_symm]
  simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    dotProduct, Matrix.mulVec, hM, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem abs_bilin_le_of_unit (Bf : Lie N →ₗ[ℝ] Lie N →ₗ[ℝ] ℝ) {K : ℝ}
    (h : ∀ Y Y' : Lie N, ‖Y‖ ≤ 1 → ‖Y'‖ ≤ 1 → |Bf Y Y'| ≤ K) (Y Y' : Lie N) :
    |Bf Y Y'| ≤ K * ‖Y‖ * ‖Y'‖ := by
  rcases eq_or_ne Y 0 with rfl | hY
  · have h0 := h 0 0 (by simp) (by simp)
    simp only [map_zero, LinearMap.zero_apply, abs_zero] at h0 ⊢
    simp
  rcases eq_or_ne Y' 0 with rfl | hY'
  · simp
  have hn : 0 < ‖Y‖ := norm_pos_iff.2 hY
  have hn' : 0 < ‖Y'‖ := norm_pos_iff.2 hY'
  have h1 := h (‖Y‖⁻¹ • Y) (‖Y'‖⁻¹ • Y') (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn'.ne'])
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hn), abs_of_pos (inv_pos.2 hn')] at h1
  have h2 : |Bf Y Y'| = ‖Y‖ * ‖Y'‖ * (‖Y‖⁻¹ * (‖Y'‖⁻¹ * |Bf Y Y'|)) := by
    field_simp
  rw [h2]
  have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hn.le hn'.le)
  linarith

/-- The norm of a block is at most a bound of its bilinear form on unit vectors. -/
theorem matOpNorm_le_of_bilin (Bf : Lie N →ₗ[ℝ] Lie N →ₗ[ℝ] ℝ) {M : Matrix (LieIdx N) (LieIdx N) ℝ}
    (hM : ∀ a b, M a b = Bf (lieBasis N a) (lieBasis N b)) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ Y Y' : Lie N, ‖Y‖ ≤ 1 → ‖Y'‖ ≤ 1 → |Bf Y Y'| ≤ K) : matOpNorm M ≤ K := by
  unfold matOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v => ?_
  set w := Matrix.toEuclideanCLM (n := LieIdx N) (𝕜 := ℝ) M v
  have h1 : ‖w‖ ^ 2 = Bf ((lieBasis N).repr.symm w) ((lieBasis N).repr.symm v) := by
    rw [bilin_repr Bf hM, real_inner_self_eq_norm_sq]
  have h2 := abs_bilin_le_of_unit Bf h ((lieBasis N).repr.symm w) ((lieBasis N).repr.symm v)
  rw [← h1, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, abs_of_nonneg (by positivity)] at h2
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

/-- The bilinear form of a block is bounded by its norm. -/
theorem abs_bilin_le (Bf : Lie N →ₗ[ℝ] Lie N →ₗ[ℝ] ℝ) {M : Matrix (LieIdx N) (LieIdx N) ℝ}
    (hM : ∀ a b, M a b = Bf (lieBasis N a) (lieBasis N b)) (Y Y' : Lie N) :
    |Bf Y Y'| ≤ matOpNorm M * ‖Y‖ * ‖Y'‖ := by
  have e : Bf Y Y' = Bf ((lieBasis N).repr.symm ((lieBasis N).repr Y))
      ((lieBasis N).repr.symm ((lieBasis N).repr Y')) := by simp
  rw [e, bilin_repr Bf hM]
  refine (abs_real_inner_le_norm _ _).trans ?_
  unfold matOpNorm
  have := (Matrix.toEuclideanCLM (n := LieIdx N) (𝕜 := ℝ) M).le_opNorm ((lieBasis N).repr Y')
  simp only [LinearIsometryEquiv.norm_map] at this ⊢
  calc ‖Y‖ * ‖Matrix.toEuclideanCLM (n := LieIdx N) (𝕜 := ℝ) M ((lieBasis N).repr Y')‖
      ≤ ‖Y‖ * (‖Matrix.toEuclideanCLM (n := LieIdx N) (𝕜 := ℝ) M‖ * ‖Y'‖) :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := by ring

end YMFlow.M456.Proofs.LocalMatrix
