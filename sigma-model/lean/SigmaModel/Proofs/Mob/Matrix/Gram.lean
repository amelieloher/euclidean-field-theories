module

public import SigmaModel.Proofs.Mob.Matrix.Gradient
public import SigmaModel.Defs.Mob.Direction
public import SigmaModel.Proofs.FormCalc.Labels.LabelBasis
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Pointwise direction and Gram comparison for MobMatrix, L5366–L5372. -/

public section

open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace SigmaModel.MobMatrix

open FormCalc MassNondegenerate

private theorem gram_quad {ι : Type} [Fintype ι] {n : ℕ}
    (y : (ι → Amb n) → Amb n) (hy : Differentiable ℝ y) (q : Config ι n)
    (v : Amb n) {t : ℝ} (ht : 0 ≤ t) :
    inner ℝ v (Matrix.toEuclideanLin (mobGram t y q) v) =
      (t * Fintype.card ι) *
        ∑ a : ι × Fin n, (fderiv ℝ (fun z => inner ℝ v (y z)) (ambient q) (frame q a)) ^ 2 := by
  classical
  let I := mobDirectionAdjoint t y q
  change inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (I.transpose * I) v) = _
  rw [Matrix.inner_toEuclideanCLM, ← Matrix.mulVec_mulVec,
    ← Matrix.dotProduct_transpose_mulVec]
  simp only [Matrix.transpose_transpose, dotProduct, ← pow_two]
  have hd (a : ι × Fin n) :
      (I.mulVec v.ofLp) a = Real.sqrt (t * Fintype.card ι) *
        fderiv ℝ (fun z => inner ℝ v (y z)) (ambient q) (frame q a) := by
    have h := ((innerSL ℝ v).hasFDerivAt.comp (ambient q) (hy _).hasFDerivAt).fderiv
    change fderiv ℝ (fun z => inner ℝ v (y z)) (ambient q) =
      (innerSL ℝ v).comp (fderiv ℝ y (ambient q)) at h
    rw [h, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    simp only [I, mobDirectionAdjoint, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul, mobJacobian, Matrix.of_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hd, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ t * Fintype.card ι),
    ← Finset.mul_sum]

/-- The Gram of a smooth direction is continuous on the configuration space. -/
theorem continuous_gram {ι : Type} [Fintype ι] {n : ℕ}
    (y : (ι → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) (t : ℝ) :
    Continuous (fun q : Config ι n => mobGram t y q) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold mobGram mobDirectionAdjoint mobJacobian
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply]
  apply continuous_finsetSum
  intro a _
  have hh : Continuous fun q : Config ι n => fderiv ℝ y (ambient q) (frame q a) :=
    ((hy.continuous_fderiv (by simp)).comp
      (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))).clm_apply
      ((Bg.Codifferential.smooth_ambFrame a).continuous.comp
        (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)))
  exact (continuous_const.mul ((EuclideanSpace.proj i).continuous.comp hh)).mul
    (continuous_const.mul ((EuclideanSpace.proj j).continuous.comp hh))

/-- The gradient lower bound in the conditional law on the offsets, with its error
expressed by the direction and operator-norm Gram discrepancies. -/
theorem direction_cost_lower {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsProbabilityMeasure ν] (hc : 0 < Fintype.card ι)
    (y : (ι → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (heq : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q,
      y (ambient (rotConfig g q)) = g (y (ambient q)))
    (e : Amb n) (he : ‖e‖ = 1) {t w : ℝ} (ht : 0 < t) (hw : 0 ≤ w)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    ‖Matrix.toEuclideanLin A e‖ ^ 2 -
      (∫ q, (2 * ‖y (ambient q) - e‖ + ‖mobGram t y q - mobProjection e‖) ∂ν) *
        soNormSq A ≤ rotCost ν w A / t := by
  classical
  let v := Matrix.toEuclideanLin A e
  let F : (ι → Amb n) → ℝ := fun z => inner ℝ v (y z)
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F := (innerSL ℝ v).contDiff.comp hy
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hc
  have hs := gradient_cost_lower ν hc w hw A hA F hF (t * Fintype.card ι)
  have hd (q : Config ι n) : fderiv ℝ F (ambient q) (rotField A q) =
      inner ℝ v (Matrix.toEuclideanLin A (y (ambient q))) := by
    have h := ((innerSL ℝ v).hasFDerivAt.comp (ambient q)
      (hy.differentiable (by simp) (ambient q)).hasFDerivAt).fderiv
    change fderiv ℝ F (ambient q) = _ at h
    rw [h, ContinuousLinearMap.comp_apply]
    change (innerSL ℝ v) (fderiv ℝ y (ambient q) (fun x =>
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A (ambient q x))) = _
    rw [equivariant_derivative y (hy.differentiable (by simp)) heq
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A) (matrix_skew A hA) q]
    rfl
  have hg (q : Config ι n) : (t * Fintype.card ι) *
      ∑ a : ι × Fin n, (fderiv ℝ F (ambient q) (frame q a)) ^ 2 =
        inner ℝ v (Matrix.toEuclideanLin (mobGram t y q) v) :=
    (gram_quad y (hy.differentiable (by simp)) q v ht.le).symm
  have hv : ‖v‖ ^ 2 ≤ soNormSq A := by
    simpa [v, he] using (LabelBasis.proof Unit n).2.2.2 A e hA
  have hve : inner ℝ e v = 0 := by
    have h := matrix_skew A hA e e
    change inner ℝ v e = -inner ℝ e v at h
    linarith [real_inner_comm v e]
  have hp : Matrix.toEuclideanLin (mobProjection e) v = v := by
    change WithLp.toLp 2 ((1 - Matrix.vecMulVec e e).mulVec v.ofLp) = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
    have hz : e.ofLp ⬝ᵥ v.ofLp = 0 := by
      simpa [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm] using hve
    simp [hz]
  have hpt (q : Config ι n) :
      ‖v‖ ^ 2 - (2 * ‖y (ambient q) - e‖ + ‖mobGram t y q - mobProjection e‖) *
          soNormSq A ≤
        2 * fderiv ℝ F (ambient q) (rotField A q) -
          (t * Fintype.card ι) *
            ∑ a : ι × Fin n, (fderiv ℝ F (ambient q) (frame q a)) ^ 2 := by
    rw [hd, hg]
    have ha := (LabelBasis.proof Unit n).2.2.2 A (y (ambient q) - e) hA
    have hab : ‖v‖ * ‖Matrix.toEuclideanLin A (y (ambient q) - e)‖ ≤
        soNormSq A * ‖y (ambient q) - e‖ := by
      apply (sq_le_sq₀ (by positivity) (mul_nonneg ((sq_nonneg ‖v‖).trans hv)
        (norm_nonneg _))).mp
      rw [mul_pow, mul_pow]
      exact (mul_le_mul hv ha (sq_nonneg _) ((sq_nonneg ‖v‖).trans hv)).trans_eq (by ring)
    have h2 := (abs_real_inner_le_norm v (Matrix.toEuclideanLin A (y (ambient q) - e))).trans hab
    rw [map_sub, inner_sub_right] at h2
    change |inner ℝ v (Matrix.toEuclideanLin A (y (ambient q))) - inner ℝ v v| ≤ _ at h2
    rw [real_inner_self_eq_norm_sq] at h2
    have hm := abs_real_inner_le_norm v
      (Matrix.toEuclideanLin (mobGram t y q - mobProjection e) v)
    have hm' := hm.trans (mul_le_mul_of_nonneg_left
      (Matrix.l2_opNorm_mulVec (mobGram t y q - mobProjection e) v) (norm_nonneg _))
    have hm'' : |inner ℝ v (Matrix.toEuclideanLin (mobGram t y q) v) - ‖v‖ ^ 2| ≤
        ‖mobGram t y q - mobProjection e‖ * soNormSq A := by
      rw [map_sub, LinearMap.sub_apply, hp, inner_sub_right, real_inner_self_eq_norm_sq] at hm'
      exact hm'.trans (by rw [show ‖v‖ * (‖mobGram t y q - mobProjection e‖ * ‖v‖) =
        ‖mobGram t y q - mobProjection e‖ * ‖v‖ ^ 2 by ring]; gcongr)
    have hlow := (abs_le.mp h2).1
    have hupp := (abs_le.mp hm'').2
    nlinarith only [hlow, hupp]
  have hi (k : Config ι n → ℝ) (hk : Continuous k) : Integrable k ν :=
    hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hyc : Continuous (fun q : Config ι n => y (ambient q)) :=
    hy.continuous.comp (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))
  have hdf (a : ι × Fin n) : Continuous fun q : Config ι n =>
      fderiv ℝ F (ambient q) (frame q a) := by
    exact ((hF.continuous_fderiv (by simp)).comp
      (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))).clm_apply
      ((Bg.Codifferential.smooth_ambFrame a).continuous.comp
        (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)))
  have hgram := continuous_gram y hy t
  have hE : Continuous fun q : Config ι n =>
      2 * ‖y (ambient q) - e‖ + ‖mobGram t y q - mobProjection e‖ :=
    (continuous_const.mul (hyc.sub continuous_const).norm).add
      (hgram.sub continuous_const).norm
  have hD : Continuous fun q : Config ι n =>
      fderiv ℝ F (ambient q) (rotField A q) := by
    simp_rw [hd]
    exact continuous_const.inner
      ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp hyc)
  have hS : Continuous fun q : Config ι n =>
      ∑ a : ι × Fin n, (fderiv ℝ F (ambient q) (frame q a)) ^ 2 :=
    continuous_finsetSum _ fun a _ => (hdf a).pow 2
  have h := integral_mono (hi _ (continuous_const.sub (hE.mul continuous_const)))
    (hi _ ((continuous_const.mul hD).sub (continuous_const.mul hS))) hpt
  change (∫ q, ‖v‖ ^ 2 - (2 * ‖y (ambient q) - e‖ +
      ‖mobGram t y q - mobProjection e‖) * soNormSq A ∂ν) ≤
      (∫ q, 2 * fderiv ℝ F (ambient q) (rotField A q) -
        (t * Fintype.card ι) *
          ∑ a : ι × Fin n, (fderiv ℝ F (ambient q) (frame q a)) ^ 2 ∂ν) at h
  rw [integral_sub (integrable_const _) ((hi _ hE).mul_const _),
    integral_mul_const, integral_const, integral_sub ((hi _ hD).const_mul _)
      ((hi _ hS).const_mul _), integral_const_mul, integral_const_mul] at h
  rw [show ν.real Set.univ = 1 by simp, one_smul] at h
  apply (le_div_iff₀ ht).2
  apply (mul_le_mul_iff_right₀ hcard).mp
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ t * Fintype.card ι by positivity)]

end SigmaModel.MobMatrix
