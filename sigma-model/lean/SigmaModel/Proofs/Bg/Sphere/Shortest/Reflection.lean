module

public import SigmaModel.Statements.Bg.Sphere.ShortestRotation
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Reflection facts for ShortestRotation and ShortestRotationCoupling

Two orthogonal hyperplane reflections give the rotations used at L3830 and L4407.
-/

public section

namespace SigmaModel.Bg.Shortest

noncomputable section

/-- Reflection through the hyperplane perpendicular to the given normal. -/
def reflection {n : ℕ} (w : Amb n) : Amb n ≃ₗᵢ[ℝ] Amb n :=
  ((ℝ ∙ w)ᗮ).reflection

theorem reflection_apply {n : ℕ} (w v : Amb n) :
    reflection w v = v - ((2 / inner ℝ w w) * inner ℝ w v) • w := by
  rw [reflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  simp only [inner_self_eq_norm_sq_to_K, neg_sub, two_nsmul, ← add_smul]
  congr 1
  rw [← two_mul, ← mul_div_assoc, div_mul_eq_mul_div]

theorem reflection_self {n : ℕ} (w : Amb n) : reflection w w = -w :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg w

theorem reflection_det {n : ℕ} {w : Amb n} (hw : w ≠ 0) :
    LinearMap.det (reflection w).toLinearMap = -1 := by
  rw [reflection, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hw, pow_one]

theorem spinMatrix_eq_toMatrix {n : ℕ} (A : Amb n →L[ℝ] Amb n) :
    spinMatrix A = Matrix.toEuclideanLin.symm A.toLinearMap := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_symm]
  ext i j
  rw [spinMatrix, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe]

theorem spinMatrix_det {n : ℕ} (A : Amb n →L[ℝ] Amb n) :
    (spinMatrix A).det = LinearMap.det A.toLinearMap := by
  rw [spinMatrix_eq_toMatrix, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_symm, LinearMap.det_toMatrix]

theorem spinMatrix_toContinuousLinearMap {n : ℕ} (A : Amb n →L[ℝ] Amb n) :
    (Matrix.toEuclideanLin (𝕜 := ℝ) (spinMatrix A)).toContinuousLinearMap = A := by
  rw [spinMatrix_eq_toMatrix, LinearEquiv.apply_symm_apply]
  rfl

/-- Apply the reflection with normal `a`, then the one with normal `w`. -/
def reflectionProduct {n : ℕ} (a w : Amb n) : Amb n →L[ℝ] Amb n :=
  ((reflection a).trans (reflection w)).toContinuousLinearEquiv.toContinuousLinearMap

theorem reflectionProduct_apply {n : ℕ} (a w v : Amb n) :
    reflectionProduct a w v = reflection w (reflection a v) := by
  unfold reflectionProduct
  rfl

theorem reflectionProduct_norm {n : ℕ} (a w v : Amb n) :
    ‖reflectionProduct a w v‖ = ‖v‖ :=
  ((reflection a).trans (reflection w)).norm_map v

theorem two_reflections_det {n : ℕ} {a w : Amb n} (ha : a ≠ 0) (hw : w ≠ 0) :
    (spinMatrix (reflectionProduct a w)).det = 1 := by
  rw [spinMatrix_det]
  change LinearMap.det ((reflection w).toLinearMap ∘ₗ (reflection a).toLinearMap) = 1
  rw [LinearMap.det_comp, reflection_det hw, reflection_det ha]
  norm_num

theorem norm_spin {n : ℕ} (a : Sph n) : ‖(a : Amb n)‖ = 1 := by
  rw [← dist_zero_right]
  exact a.property

theorem inner_self_spin {n : ℕ} (a : Sph n) : inner ℝ (a : Amb n) (a : Amb n) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_spin, one_pow]

theorem spin_ne_zero {n : ℕ} (a : Sph n) : (a : Amb n) ≠ 0 := by
  intro h
  simpa [h] using norm_spin a

end

end SigmaModel.Bg.Shortest
