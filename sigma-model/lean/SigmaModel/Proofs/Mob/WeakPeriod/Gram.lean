module

public import SigmaModel.Defs.Mob.Direction
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import SigmaModel.Proofs.FormCalc.Cost.PlaneNorm

/-!
# Gram estimates for the torus trial of MobCostWeakPeriod
L5392–L5399. The Gram controls the energy and the Hilbert-Schmidt square
of the derivative on the tangent frame.
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace SigmaModel.MobWeakPeriod

open FormCalc

theorem gramQuad {ι : Type} [Fintype ι] {n : ℕ}
    (y : (ι → Amb n) → Amb n) (q : Config ι n)
    (v : Amb n) {t : ℝ} (ht : 0 ≤ t) :
    inner ℝ v (Matrix.toEuclideanLin (mobGram t y q) v) =
      (t * Fintype.card ι) *
        ∑ a : ι × Fin n, (inner ℝ v (fderiv ℝ y (ambient q) (frame q a))) ^ 2 := by
  classical
  let J := mobDirectionAdjoint t y q
  change inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (J.transpose * J) v) = _
  rw [Matrix.inner_toEuclideanCLM, ← Matrix.mulVec_mulVec,
    ← Matrix.dotProduct_transpose_mulVec]
  simp only [Matrix.transpose_transpose, dotProduct, ← pow_two]
  have hd (a : ι × Fin n) :
      (J.mulVec v.ofLp) a = Real.sqrt (t * Fintype.card ι) *
        inner ℝ v (fderiv ℝ y (ambient q) (frame q a)) := by
    simp only [J, mobDirectionAdjoint, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul, mobJacobian, Matrix.of_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hd, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ t * Fintype.card ι),
    ← Finset.mul_sum]

theorem gramQuad_le {ι : Type} [Fintype ι] {n : ℕ}
    (y : (ι → Amb n) → Amb n) (q : Config ι n)
    (v : Amb n) {t : ℝ} (ht : 0 ≤ t) :
    (t * Fintype.card ι) *
      ∑ a : ι × Fin n, (inner ℝ v (fderiv ℝ y (ambient q) (frame q a))) ^ 2 ≤
    ‖mobGram t y q‖ * ‖v‖ ^ 2 := by
  rw [← gramQuad y q v ht]
  calc
    _ ≤ |inner ℝ v (Matrix.toEuclideanLin (mobGram t y q) v)| := le_abs_self _
    _ ≤ ‖v‖ * ‖Matrix.toEuclideanLin (mobGram t y q) v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖mobGram t y q‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec (mobGram t y q) v)
        (norm_nonneg v)
    _ = _ := by ring

theorem gramTrace_le {ι : Type} [Fintype ι] {n : ℕ}
    (y : (ι → Amb n) → Amb n) (q : Config ι n) {t : ℝ} (ht : 0 ≤ t) :
    (t * Fintype.card ι) * ∑ a : ι × Fin n, ‖fderiv ℝ y (ambient q) (frame q a)‖ ^ 2 ≤
      (n : ℝ) * ‖mobGram t y q‖ := by
  have h (i : Fin n) := gramQuad_le y q (EuclideanSpace.single i 1) ht
  have he (i : Fin n) :
      ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  simp only [he, one_pow, mul_one, EuclideanSpace.inner_single_left, conj_trivial,
    one_mul] at h
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hs

theorem projection_norm_le {n : ℕ} (e : Amb n) (he : e = 0 ∨ ‖e‖ = 1) :
    ‖mobProjection e‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  have hp : Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (mobProjection e) v =
      v - inner ℝ e v • e := by
    change WithLp.toLp 2 ((1 - Matrix.vecMulVec e e).mulVec v.ofLp) = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
    have hz : e.ofLp ⬝ᵥ v.ofLp = inner ℝ e v := by
      simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]
    rw [hz]
    ext i
    simp
  change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (mobProjection e) v‖ ≤ _
  rw [hp, one_mul]
  rcases he with rfl | he
  · simp
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs,
    real_inner_smul_right, real_inner_comm v]
  ring_nf
  exact sub_le_self _ (sq_nonneg _)

end SigmaModel.MobWeakPeriod
