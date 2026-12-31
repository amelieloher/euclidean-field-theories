module

public import SigmaModel.Proofs.FieldLimit.Coupling.GaussianCompare
import all SigmaModel.Proofs.FieldLimit.Coupling.GaussianCompare
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Positive target covariance matrices for the Gaussian completion, L8208–L8236. -/

public section

open MeasureTheory Matrix
open scoped Matrix ENNReal InnerProductSpace

namespace SigmaModel

/-- The tangent projection is positive semidefinite for a unit vector. -/
theorem mobProjection_posSemidef {n : ℕ} (e : Amb n) (he : ‖e‖ = 1) :
    (mobProjection e).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [mobProjection, conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, star_trivial, eq_comm, mul_comm]
  · intro v
    let w : Amb n := WithLp.toLp 2 v
    have hq : star v ⬝ᵥ mobProjection e *ᵥ v =
        ∑ i, ∑ j, w i * mobProjection e i j * w j := by
      simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum, mul_assoc]
      rfl
    rw [hq, projection_quad, real_inner_self_eq_norm_sq]
    have h := abs_real_inner_le_norm e w
    rw [he, one_mul] at h
    nlinarith only [pow_le_pow_left₀ (abs_nonneg _) h 2, sq_abs (inner ℝ e w)]

/-- The covariance of the projected noise is positive semidefinite on every
unit direction, including when the profile Gram matrix is singular. -/
theorem fieldNoiseCovariance_posSemidef {n J : ℕ} (e : Amb n) (he : ‖e‖ = 1)
    (a : Fin J → ℝ × E2 → ℝ) (ha : ∀ i, MemLp (a i) 2 volume) :
    (fieldNoiseCovariance a e).PosSemidef := by
  let M : Matrix (Fin J) (Fin J) ℝ := Matrix.of fun i j => ∫ z, a i z * a j z
  have hM : M.PosSemidef := by
    have heq : M = Matrix.gram ℝ (fun i => (ha i).toLp (a i)) := by
      ext i j
      simp only [M, Matrix.of_apply, Matrix.gram_apply, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(ha i).coeFn_toLp, (ha j).coeFn_toLp] with z hi hj
      rw [hi, hj, Real.inner_apply]
    rw [heq]
    exact Matrix.posSemidef_gram ℝ _
  have hP := mobProjection_posSemidef e he
  have h := ((hM.kronecker hP).submatrix (finProdFinEquiv.symm :
    Fin (J * n) → Fin J × Fin n)).smul (a := (2 : ℝ)) (by norm_num)
  convert h using 1
  ext i j
  simp only [fieldNoiseCovariance, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, M]
  ring

/-- Each diagonal entry of a unit-direction projection is bounded by one. -/
theorem mobProjection_diag_le_one {n : ℕ} (e : Amb n) (i : Fin n) :
    mobProjection e i i ≤ 1 := by
  simp only [mobProjection, Matrix.sub_apply, Matrix.one_apply, ite_true,
    Matrix.vecMulVec_apply]
  nlinarith [sq_nonneg (e i)]

/-- A trace budget for the target covariance in terms of the individual
white-noise test energies. -/
theorem fieldNoiseCovariance_trace_le {n J : ℕ} (e : Amb n)
    (a : Fin J → ℝ × E2 → ℝ) :
    (fieldNoiseCovariance a e).trace ≤ 2 * (n : ℝ) * ∑ i, ∫ z, a i z ^ 2 := by
  unfold Matrix.trace
  calc
    _ = ∑ ij : Fin J × Fin n, 2 * mobProjection e ij.2 ij.2 * ∫ z, a ij.1 z ^ 2 := by
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [fieldNoiseCovariance, Matrix.diag_apply, Matrix.of_apply, Equiv.symm_apply_apply,
        pow_two]
    _ ≤ ∑ ij : Fin J × Fin n, 2 * ∫ z, a ij.1 z ^ 2 := by
      refine Finset.sum_le_sum fun ij _ => ?_
      have h := mul_le_mul_of_nonneg_right (mobProjection_diag_le_one e ij.2)
        (show 0 ≤ ∫ z, a ij.1 z ^ 2 from integral_nonneg fun _ => sq_nonneg _)
      nlinarith only [h]
    _ = _ := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

theorem fieldNoiseCovariance_measurable {n J : ℕ} (a : Fin J → ℝ × E2 → ℝ) :
    Measurable (fieldNoiseCovariance (n := n) a) := by
  refine Matrix.measurable_iff.mpr fun i j => ?_
  simp only [fieldNoiseCovariance, Matrix.of_apply, mobProjection, Matrix.sub_apply,
    Matrix.vecMulVec_apply]
  fun_prop

end SigmaModel
