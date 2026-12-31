module

public import SigmaModel.Proofs.Mob.ProjectionGram.Matrix

/-! Quadratic error when replacing observed spins by microscopic means, L5286 and L5321. -/

public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace SigmaModel.MobProjectionGramAux

theorem projection_norm_sq {n : ℕ} (e w : Amb n) (he : e = 0 ∨ ‖e‖ = 1) :
    ‖toEuclideanLin (mobProjection e) w‖ ^ 2 = ‖w‖ ^ 2 - inner ℝ e w ^ 2 := by
  rcases he with rfl | he
  · simp [projection_apply]
  rw [projection_apply, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    he, real_inner_smul_right, real_inner_comm w e]
  ring

theorem projection_tangent {n : ℕ} (e w : Amb n) (he : e = 0 ∨ ‖e‖ = 1) :
    inner ℝ e (toEuclideanLin (mobProjection e) w) = 0 := by
  rcases he with rfl | he
  · simp
  rw [projection_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

theorem projection_vector_norm {n : ℕ} (e w : Amb n) (he : ‖e‖ ≤ 1) :
    ‖toEuclideanLin (mobProjection e) w‖ ≤ ‖w‖ := by
  have h := l2_opNorm_mulVec (mobProjection e) w
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (projection_norm e he))

/-- The squared-length comparison uses the small chord in the rank-one term.
The error in the parent tangent is quadratic. -/
theorem projected_length_compare {n : ℕ} (e v : Amb n) (u z : Sph n) (w : Amb n)
    (hv : v = 0 ∨ ‖v‖ = 1)
    (hw : ‖w‖ = 1) (ht : inner ℝ e w = 0)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let w₀ := toEuclideanLin (mobProjection (u : Amb n)) w
    |‖toEuclideanLin (mobProjection v) w‖ ^ 2 -
        ‖toEuclideanLin (mobProjection (z : Amb n)) w₀‖ ^ 2| ≤
      7 * ε⁻¹ * (‖e - (u : Amb n)‖ ^ 2 + ‖v - (z : Amb n)‖ ^ 2) +
        ε * ‖(z : Amb n) - u‖ ^ 2 := by
  intro w₀
  let d := ‖e - (u : Amb n)‖
  let f := ‖v - (z : Amb n)‖
  let t := ‖(z : Amb n) - u‖
  let x := inner ℝ v w
  let y := inner ℝ (z : Amb n) w₀
  have hu : ‖(u : Amb n)‖ = 1 := by simp
  have hz : ‖(z : Amb n)‖ = 1 := by simp
  have hw₀ : ‖w₀‖ ≤ 1 := (projection_vector_norm _ _ hu.le).trans_eq hw
  have hy : |y| ≤ t := by
    have h := projection_tangent (u : Amb n) w (Or.inr hu)
    have h' := abs_real_inner_le_norm ((z : Amb n) - u) w₀
    rw [inner_sub_left, show inner ℝ (u : Amb n) w₀ = 0 from h, sub_zero] at h'
    exact h'.trans (mul_le_of_le_one_right (norm_nonneg _) hw₀)
  have hd : |inner ℝ (u : Amb n) w| ≤ d := by
    have h := abs_real_inner_le_norm (e - (u : Amb n)) w
    rw [inner_sub_left, ht, zero_sub, abs_neg, hw, mul_one] at h
    exact h
  have hwsub : ‖w - w₀‖ ≤ d := by
    dsimp [w₀]
    rw [projection_apply, sub_sub_cancel, norm_smul, Real.norm_eq_abs, hu, mul_one]
    exact hd
  have hxy : |x - y| ≤ d + f := by
    have h₁ := abs_real_inner_le_norm (v - (z : Amb n)) w
    have h₂ := abs_real_inner_le_norm (z : Amb n) (w - w₀)
    rw [inner_sub_left, hw, mul_one] at h₁
    rw [inner_sub_right, hz, one_mul] at h₂
    dsimp [x, y]
    rw [show inner ℝ v w - inner ℝ (z : Amb n) w₀ =
      (inner ℝ v w - inner ℝ (z : Amb n) w) +
        (inner ℝ (z : Amb n) w - inner ℝ (z : Amb n) w₀) by ring]
    exact (abs_add_le _ _).trans (by linarith [h₂.trans hwsub])
  have hsum : |x + y| ≤ d + f + 2 * t := by
    rw [show x + y = (x - y) + (y + y) by ring]
    exact (abs_add_le _ _).trans (by linarith [(abs_add_le y y).trans (by linarith : _ ≤ 2*t)])
  have hsq : |x ^ 2 - y ^ 2| ≤ (d + f) * (d + f + 2 * t) := by
    rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul]
    exact mul_le_mul hxy hsum (abs_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hpar : |‖w‖ ^ 2 - ‖w₀‖ ^ 2| ≤ d ^ 2 := by
    rw [show ‖w₀‖ ^ 2 = ‖w‖ ^ 2 - inner ℝ (u : Amb n) w ^ 2 from
      projection_norm_sq _ _ (Or.inr hu)]
    rw [show ‖w‖ ^ 2 - (‖w‖ ^ 2 - inner ℝ (u : Amb n) w ^ 2) =
      inner ℝ (u : Amb n) w ^ 2 by ring, abs_of_nonneg (sq_nonneg _)]
    rw [← sq_abs (inner ℝ (u : Amb n) w)]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [projection_norm_sq _ _ hv, projection_norm_sq _ _ (Or.inr hz)]
  change |‖w‖ ^ 2 - x ^ 2 - (‖w₀‖ ^ 2 - y ^ 2)| ≤ _
  rw [show ‖w‖ ^ 2 - x ^ 2 - (‖w₀‖ ^ 2 - y ^ 2) =
    (‖w‖ ^ 2 - ‖w₀‖ ^ 2) - (x ^ 2 - y ^ 2) by ring]
  refine (abs_sub _ _).trans ((add_le_add hpar hsq).trans ?_)
  have hdf : (d + f) ^ 2 ≤ 2 * (d ^ 2 + f ^ 2) := by nlinarith [sq_nonneg (d-f)]
  have hyoung : 2 * (d + f) * t ≤ ε⁻¹ * (d + f) ^ 2 + ε * t ^ 2 := by
    apply (mul_le_mul_iff_of_pos_right hε).mp
    rw [add_mul, show ε⁻¹ * (d + f) ^ 2 * ε = (d + f) ^ 2 by field_simp]
    nlinarith only [sq_nonneg (d + f - ε * t)]
  have hInv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  have h1 := mul_le_mul_of_nonneg_left hdf (inv_nonneg.mpr hε.le)
  have h2 := mul_le_mul_of_nonneg_right hInv (show 0 ≤ d ^ 2 + f ^ 2 by positivity)
  change d ^ 2 + (d + f) * (d + f + 2 * t) ≤
    7 * ε⁻¹ * (d ^ 2 + f ^ 2) + ε * t ^ 2
  nlinarith only [hdf, hyoung, h1, h2, sq_nonneg f]

end SigmaModel.MobProjectionGramAux
