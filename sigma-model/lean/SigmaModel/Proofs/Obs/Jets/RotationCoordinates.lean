module

public import SigmaModel.Statements.Obs.Jets
public import SigmaModel.Proofs.Bg.Sphere.Calculus.HorizontalGenerator
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Operator coordinates for rotation and spin jets

The rotations of L1074–L1078 act by exponentials of skew endomorphisms.
The tangent generator used at L1818 gives a linear lift of each spin direction.
-/

public section

namespace SigmaModel.ObsJets

open Bg ContinuousLinearMap NormedSpace
open scoped Matrix Matrix.Norms.Operator

noncomputable section

abbrev SpinEnd (n : ℕ) := Amb n →L[ℝ] Amb n

/-- Use the Euclidean operator norm on the matrix action. -/
def matrixEnd (n : ℕ) : Matrix (Fin n) (Fin n) ℝ ≃ₐ[ℝ] SpinEnd n :=
  (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).trans
    { LinearMap.toContinuousLinearMap with
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }

theorem matrixEnd_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Amb n) :
    matrixEnd n M v = Matrix.toEuclideanLin M v := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rfl

theorem matrixEnd_star {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixEnd n (star M) = star (matrixEnd n M) := by
  ext v
  rw [matrixEnd_apply, Matrix.star_eq_conjTranspose, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_conjTranspose, star_eq_adjoint]
  rfl

theorem matrixEnd_exp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixEnd n (exp M) = exp (matrixEnd n M) := by
  exact map_exp (matrixEnd n) (matrixEnd n).toLinearMap.continuous_of_finiteDimensional M

/-- The skew matrix of a skew endomorphism. -/
def matrixOfSkew {n : ℕ} (L : SpinEnd n) (hL : SpinSkew L) : Skew n :=
  ⟨(matrixEnd n).symm L, by
    apply skewAdjoint.mem_iff.mpr
    apply (matrixEnd n).injective
    rw [matrixEnd_star, map_neg, AlgEquiv.apply_symm_apply]
    rw [star_eq_adjoint]
    ext1 u
    apply ext_inner_left ℝ
    intro v
    rw [adjoint_inner_right, neg_apply, inner_neg_right]
    exact hL v u⟩

@[simp] theorem matrixEnd_matrixOfSkew {n : ℕ} (L : SpinEnd n) (hL : SpinSkew L) :
    matrixEnd n (matrixOfSkew L hL : Matrix (Fin n) (Fin n) ℝ) = L :=
  (matrixEnd n).apply_symm_apply L

theorem skewRot_ambient {n : ℕ} (A : Skew n) (q : Sph n) :
    (skewRot A q : Amb n) = exp (matrixEnd n A) q := by
  change Matrix.toEuclideanLin (exp (A : Matrix (Fin n) (Fin n) ℝ)) q = _
  rw [← matrixEnd_apply, matrixEnd_exp]

theorem rotateSpins_ambient {ι : Type*} {m n : ℕ} (A : Fin m → ι → Skew n)
    (z : Fin m → ℝ) (q : Config ι n) (i : ι) :
    (rotateSpins A z q i : Amb n) = exp (∑ j, z j • matrixEnd n (A j i)) (q i) := by
  rw [rotateSpins, skewRot_ambient]
  congr 2
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]

/-- The tangent projection, expressed as a linear operator on the ambient space. -/
def tangentPart {n : ℕ} (q : Sph n) : SpinEnd n :=
  ContinuousLinearMap.id ℝ (Amb n) - (innerSL ℝ (q : Amb n)).smulRight (q : Amb n)

@[simp] theorem tangentPart_apply {n : ℕ} (q : Sph n) (v : Amb n) :
    tangentPart q v = spinProj (q : Amb n) v := by
  simp [tangentPart, spinProj]

theorem tangentPart_inner {n : ℕ} (q : Sph n) (v : Amb n) :
    inner ℝ (q : Amb n) (tangentPart q v) = 0 := by
  simp [spinProj, inner_sub_right, real_inner_smul_right]

theorem tangentPart_norm {n : ℕ} (q : Sph n) : ‖tangentPart q‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, tangentPart_apply]
  have hq : ‖(q : Amb n)‖ = 1 := by simp
  have h : ‖spinProj (q : Amb n) v‖ ^ 2 =
      ‖v‖ ^ 2 - inner ℝ (q : Amb n) v ^ 2 := by
    rw [spinProj, norm_sub_sq_real, norm_smul, hq, real_inner_smul_right,
      real_inner_comm v (q : Amb n)]
    rw [mul_one, Real.norm_eq_abs, sq_abs]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (h.trans_le (sub_le_self _ (sq_nonneg _)))

/-- The linear lift of an ambient vector to the skew generator of its tangent part. -/
def spinLift {n : ℕ} (q : Sph n) : Amb n →L[ℝ] SpinEnd n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => spinGenerator q (tangentPart q v)
      map_add' := fun v u => by
        ext1 x
        simp only [spinGenerator, map_add, sub_apply, smulRight_apply, smul_add,
          add_smul, add_apply]
        abel
      map_smul' := fun a v => by
        ext1 x
        simp only [spinGenerator, map_smul, RingHom.id_apply, sub_apply, smulRight_apply,
          smul_apply, smul_sub, smul_smul, smul_eq_mul, mul_comm] }

theorem spinLift_skew {n : ℕ} (q : Sph n) (v : Amb n) : SpinSkew (spinLift q v) :=
  (HorizontalGenerator.proof n q _ (tangentPart_inner q v)).1

theorem spinLift_apply_spin {n : ℕ} (q : Sph n) (v : Amb n) :
    spinLift q v q = tangentPart q v :=
  (HorizontalGenerator.proof n q _ (tangentPart_inner q v)).2.1

theorem spinLift_norm {n : ℕ} (q : Sph n) : ‖spinLift q‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun v => ?_
  change ‖spinGenerator q (tangentPart q v)‖ ≤ _
  rw [(HorizontalGenerator.proof n q _ (tangentPart_inner q v)).2.2.1]
  exact ((tangentPart q).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (tangentPart_norm q) (norm_nonneg v))

end

end SigmaModel.ObsJets
