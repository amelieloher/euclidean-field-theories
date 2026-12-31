module

public import SigmaModel.Proofs.Bg.Gauss.Measure.Affine
public import Mathlib.Data.Matrix.Block

/-!
# Adding deterministic Gaussian coordinates
L3489. The output coordinates and mean velocities can be inserted as
Gaussian legs of zero covariance, with the same affine measure on the
remaining coordinates.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory ProbabilityTheory
open scoped Matrix

/-- Affine Gaussian image in ordinary coordinates. -/
theorem gaussianCoords_affine_image {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (m : I → ℝ) (b : J → ℝ) (S : Matrix I I ℝ)
    (A : Matrix J I ℝ) (hS : S.PosSemidef) :
    (gaussianCoords m S).map (fun z => b + A *ᵥ z) =
      gaussianCoords (b + A *ᵥ m) (A * S * Aᵀ) := by
  let L := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap
  have h := GaussianAffineImage.proof (WithLp.toLp 2 m) (WithLp.toLp 2 b) S A hS
  change (multivariateGaussian (WithLp.toLp 2 m) S).map
      (fun z => WithLp.toLp 2 b + L z) =
    multivariateGaussian (WithLp.toLp 2 b + L (WithLp.toLp 2 m)) (A * S * Aᵀ) at h
  have hm : Measurable (fun z : I → ℝ => b + A *ᵥ z) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  have hI : Measurable (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) := by fun_prop
  have hJ : Measurable (WithLp.ofLp : EuclideanSpace ℝ J → J → ℝ) := by fun_prop
  have hL : Measurable (fun z : EuclideanSpace ℝ I => WithLp.toLp 2 b + L z) := by fun_prop
  unfold gaussianCoords
  rw [Measure.map_map hm hI]
  change (multivariateGaussian (WithLp.toLp 2 m) S).map
    (WithLp.ofLp ∘ fun z => WithLp.toLp 2 b + L z) = _
  rw [← Measure.map_map hJ hL, h]
  rfl

/-- A Gaussian field with appended deterministic coordinates has block covariance
with a zero block on those coordinates. -/
theorem gaussianCoords_append_deterministic {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (m : I → ℝ) (w : J → ℝ) (P : Matrix I I ℝ) (hP : P.PosSemidef) :
    (Matrix.fromBlocks P (0 : Matrix I J ℝ) 0 0).PosSemidef ∧
      (gaussianCoords m P).map (fun z => Sum.elim z w) =
        gaussianCoords (Sum.elim m w) (Matrix.fromBlocks P 0 0 0) := by
  let A : Matrix (I ⊕ J) I ℝ := fun i j => if i = Sum.inl j then 1 else 0
  let b : I ⊕ J → ℝ := Sum.elim (fun _ => 0) w
  have hA (z : I → ℝ) : b + A *ᵥ z = Sum.elim z w := by
    funext i
    cases i <;> simp [b, A, Matrix.mulVec, dotProduct]
  have hC : A * P * Aᵀ = Matrix.fromBlocks P (0 : Matrix I J ℝ) 0 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    cases i <;> cases j <;> simp [A, ite_mul, mul_ite, eq_comm]
  refine ⟨?_, ?_⟩
  · rw [← hC]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same A
  · have h := gaussianCoords_affine_image m b P A hP
    simp only [hA, hC] at h
    exact h

/-- Tagged deterministic legs, with distance inherited from the untagged coordinate. -/
theorem gaussianCoords_tagged_deterministic {I : Type*} [Fintype I] [DecidableEq I]
    (m h : I → ℝ) (P : Matrix I I ℝ) (hP : P.PosSemidef) :
    let C : Matrix (I × Bool) (I × Bool) ℝ := fun i j =>
      if i.2 = false ∧ j.2 = false then P i.1 j.1 else 0
    C.PosSemidef ∧
      (gaussianCoords m P).map (fun z (i : I × Bool) => if i.2 then h i.1 else z i.1) =
        gaussianCoords (fun i => if i.2 then h i.1 else m i.1) C := by
  intro C
  let A : Matrix (I × Bool) I ℝ := fun i j => if i.2 = false ∧ i.1 = j then 1 else 0
  let b : I × Bool → ℝ := fun i => if i.2 then h i.1 else 0
  have hA (z : I → ℝ) : b + A *ᵥ z = fun i => if i.2 then h i.1 else z i.1 := by
    funext i
    cases i with
    | mk x t => cases t <;> simp [A, b, Matrix.mulVec, dotProduct]
  have hC : A * P * Aᵀ = C := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    obtain ⟨i, t⟩ := i
    obtain ⟨j, s⟩ := j
    cases t <;> cases s <;> simp [A, C, ite_mul, mul_ite]
  refine ⟨?_, ?_⟩
  · rw [← hC]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same A
  · have hh := gaussianCoords_affine_image m b P A hP
    simp only [hA, hC] at hh
    exact hh

end SigmaModel.SpinSource
