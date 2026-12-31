module

public import SigmaModel.Statements.Mob.Direction
public import SigmaModel.Proofs.Mob.NormalizerDerivative.Denominator
public import SigmaModel.Proofs.Mob.NormalizerDerivative.RadialDifferential

/-!
# Derivative stability for the smoothed normalization

MobNormalizerDerivative, L5308–L5311.
-/

public section

namespace SigmaModel

open InnerProductSpace ContinuousLinearMap

namespace MobNormalizerDerivative

private theorem projection_clm {n : ℕ} (e : Amb n) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (mobProjection e) =
      ContinuousLinearMap.id ℝ (Amb n) - rankOne ℝ e e := by
  have h : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (Matrix.vecMulVec e e) =
      rankOne ℝ e e := by
    have he := congrArg (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n))
      (InnerProductSpace.symm_toEuclideanLin_rankOne e e)
    simp only [LinearEquiv.apply_symm_apply] at he
    have hstar : star (WithLp.ofLp e) = WithLp.ofLp e := by ext i; simp
    rw [hstar] at he
    apply ContinuousLinearMap.ext
    intro w
    exact (LinearMap.congr_fun he w).symm
  rw [mobProjection, map_sub, map_one, h]
  rfl

end MobNormalizerDerivative

theorem MobNormalizerDerivative.proof : MobNormalizerDerivative.Stmt := by
  intro n ρ hρ c b hc hb hcut z e m he hm hlo herr
  have ha : 0 < c * mobEpsilon b := mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)
  have hmrange : 1 - 2 * c * mobEpsilon b ≤ m := by
    nlinarith only [hlo, ha]
  have hmr : 1 / 2 < m := by
    nlinarith only [hlo, ha, hcut]
  have hnorm : ‖m • e‖ = m := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), he, mul_one]
  have hzrange : 1 - 2 * c * mobEpsilon b ≤ ‖z‖ := by
    have h := norm_sub_norm_le (m • e) z
    rw [hnorm, norm_sub_rev] at h
    nlinarith only [h, herr, hlo]
  have hzr : 1 / 2 < ‖z‖ := by
    nlinarith only [ha, hcut, hzrange]
  have hd := MobNormalizerDerivative.hasFDerivAt_radial_of
    (show ‖z‖ ≠ 0 by linarith)
    (MobNormalizerDerivative.denom_eq hρ ha.le hzrange)
    (MobNormalizerDerivative.denom_hasDerivAt hρ ha hzrange)
  have hfd : fderiv ℝ (mobNormalize ρ c b) z =
      ‖z‖⁻¹ • (ContinuousLinearMap.id ℝ (Amb n) -
        rankOne ℝ (‖z‖⁻¹ • z) (‖z‖⁻¹ • z)) := by
    exact hd.fderiv
  have hn : ‖m • e‖⁻¹ • (m • e) = e := by
    rw [hnorm, smul_smul, inv_mul_cancel₀ (by linarith : m ≠ 0), one_smul]
  have h := MobNormalizerDerivative.norm_radialDifferential_sub_le
    (z := z) (w := m • e) (a := 1 / 2) (by norm_num) hzr.le
    (by rw [hnorm]; exact hmr.le)
  rw [hn, hnorm] at h
  refine ⟨24, by norm_num, by norm_num, ?_⟩
  rw [hfd, MobNormalizerDerivative.denom_eq hρ ha.le hmrange,
    MobNormalizerDerivative.projection_clm]
  convert h using 1
  norm_num

end SigmaModel
