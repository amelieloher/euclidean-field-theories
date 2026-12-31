module

public import SigmaModel.Defs.Spin.Auxiliary
import SigmaModel.Proofs.Bg.Gauss.Measure.Affine
import SigmaModel.Proofs.Bg.Sphere.Shortest.Reflection
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Rotation of the auxiliary Gaussian for SpinOutputRegular

Paper 1, L3297–L3302 and L5218. Orthogonal rotation in the spin coordinates
commutes with the site covariance.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix Kronecker RealInnerProductSpace

namespace SigmaModel.SpinOutput

/-- The rotation acting independently on the Gaussian coordinates of each site. -/
noncomputable def gaussianRotation {X : Type} [DecidableEq X] {n : ℕ}
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) : Matrix (X × Fin n) (X × Fin n) ℝ :=
  (1 : Matrix X X ℝ) ⊗ₖ Bg.spinMatrix R.toContinuousLinearMap

private theorem spin_matrix_orthogonal {n : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n) :
    let A := Bg.spinMatrix R.toContinuousLinearMap
    A * Aᵀ = 1 := by
  intro A
  have h : Aᵀ * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have he := R.inner_map_map (EuclideanSpace.basisFun (ι := Fin n) ℝ i)
      (EuclideanSpace.basisFun (ι := Fin n) ℝ j)
    rw [(EuclideanSpace.basisFun (ι := Fin n) ℝ).inner_eq_ite, PiLp.inner_apply] at he
    simpa [A, Bg.spinMatrix, EuclideanSpace.basisFun_apply, RCLike.inner_apply, mul_comm] using he
  exact mul_eq_one_comm.mp h

/-- The rotated covariance equals the unrotated copy at every site. -/
theorem gaussianRotation_covariance {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (C : Matrix X X ℝ) :
    gaussianRotation R * spinCovCoords n C * (gaussianRotation R)ᵀ = spinCovCoords n C := by
  have hc : spinCovCoords n C = C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext ⟨x, i⟩ ⟨y, j⟩
    by_cases h : i = j <;> simp [spinCovCoords, h]
  rw [hc, gaussianRotation, ← kroneckerMap_transpose, transpose_one,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
    spin_matrix_orthogonal]

/-- Applying the coordinate rotation is the same as rotating the spin vector at each site. -/
theorem gaussianRotation_apply {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (z : X × Fin n → ℝ) (x : X) (i : Fin n) :
    (gaussianRotation R *ᵥ z) (x, i) =
      R (WithLp.toLp 2 fun j => z (x, j)) i := by
  let A := Bg.spinMatrix R.toContinuousLinearMap
  have hA := Bg.Shortest.spinMatrix_toContinuousLinearMap R.toContinuousLinearMap
  have he : (A *ᵥ (fun j => z (x, j))) i = R (WithLp.toLp 2 fun j => z (x, j)) i := by
    exact congrArg (fun F : Amb n →L[ℝ] Amb n =>
      F (WithLp.toLp 2 fun j => z (x, j)) i) hA
  rw [← he]
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp [gaussianRotation, Matrix.one_apply, Matrix.mulVec, dotProduct, A, ite_mul]

private theorem gaussian_coords_map {I : Type} [Fintype I] [DecidableEq I]
    (m : I → ℝ) (P A : Matrix I I ℝ) (hP : P.PosSemidef) :
    (Bg.gaussianCoords m P).map (fun z => A *ᵥ z) = Bg.gaussianCoords (A *ᵥ m) (A * P * Aᵀ) := by
  let L := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap
  have h := Bg.GaussianAffineImage.proof (WithLp.toLp 2 m) 0 P A hP
  change (multivariateGaussian (WithLp.toLp 2 m) P).map (fun z => 0 + L z) =
    multivariateGaussian (0 + L (WithLp.toLp 2 m)) (A * P * Aᵀ) at h
  simp only [zero_add] at h
  have hL : Measurable (fun z : I → ℝ => A *ᵥ z) := by unfold Matrix.mulVec dotProduct; fun_prop
  have hE : Measurable (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) := by fun_prop
  unfold Bg.gaussianCoords
  rw [Measure.map_map hL hE]
  change (multivariateGaussian (WithLp.toLp 2 m) P).map (WithLp.ofLp ∘ L) = _
  rw [← Measure.map_map hE L.continuous.measurable, h]
  rfl

/-- Rotating the Gaussian changes its mean by the same coordinate rotation. -/
theorem gaussianRotation_measure {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (m : X × Fin n → ℝ) (C : Matrix X X ℝ)
    (hC : (spinCovCoords n C).PosSemidef) :
    (Bg.gaussianCoords m (spinCovCoords n C)).map (fun z => gaussianRotation R *ᵥ z) =
      Bg.gaussianCoords (gaussianRotation R *ᵥ m) (spinCovCoords n C) := by
  rw [gaussian_coords_map m _ _ hC, gaussianRotation_covariance]

/-- Rotating the spin coordinates also preserves the precision quadratic form. -/
theorem gaussianRotation_precision {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (C : Matrix X X ℝ) :
    (gaussianRotation R)ᵀ * spinCovCoords n C * gaussianRotation R = spinCovCoords n C := by
  have hc : spinCovCoords n C = C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext ⟨x, i⟩ ⟨y, j⟩
    by_cases h : i = j <;> simp [spinCovCoords, h]
  have hr := mul_eq_one_comm.mp (spin_matrix_orthogonal R)
  rw [hc, gaussianRotation, ← kroneckerMap_transpose, transpose_one,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hr]

theorem gaussianRotation_dot {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (u v : X × Fin n → ℝ) :
    (gaussianRotation R *ᵥ u) ⬝ᵥ (gaussianRotation R *ᵥ v) = u ⬝ᵥ v := by
  have hI : spinCovCoords n (1 : Matrix X X ℝ) = 1 := by
    ext ⟨x, i⟩ ⟨y, j⟩
    by_cases hi : i = j <;> simp [spinCovCoords, Matrix.one_apply, Prod.mk.injEq, hi]
  have h := gaussianRotation_precision R (1 : Matrix X X ℝ)
  rw [hI, Matrix.mul_one] at h
  rw [dotProduct_comm, ← dotProduct_transpose_mulVec, mulVec_mulVec, h, one_mulVec,
    dotProduct_comm]

theorem gaussianRotation_quadratic {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (H : Matrix X X ℝ) (w z : X × Fin n → ℝ) :
    spinChartQuadratic (spinCovCoords n H) (gaussianRotation R *ᵥ w) (gaussianRotation R *ᵥ z) =
      spinChartQuadratic (spinCovCoords n H) w z := by
  have hform :
      (gaussianRotation R *ᵥ z) ⬝ᵥ
        (spinCovCoords n H *ᵥ (gaussianRotation R *ᵥ z)) = z ⬝ᵥ (spinCovCoords n H *ᵥ z) := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec (gaussianRotation R)
      z _, mulVec_mulVec, mulVec_mulVec, gaussianRotation_precision,
      dotProduct_comm]
  have hq (a s : X × Fin n → ℝ) :
      spinChartQuadratic (spinCovCoords n H) a s =
        (s ⬝ᵥ (spinCovCoords n H *ᵥ s)) / 2 - a ⬝ᵥ s := by
    unfold spinChartQuadratic
    congr 1
    · congr 1
      rw [dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      change (∑ j, s i * spinCovCoords n H i j * s j) =
        s i * ∑ j, spinCovCoords n H i j * s j
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · exact dotProduct_comm _ _
  rw [hq, hq, hform, gaussianRotation_dot]

end SigmaModel.SpinOutput
