module

public import SigmaModel.Defs.Drift.Tensors
import SigmaModel.Proofs.Bg.Gauss.Measure.Affine
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Vec

/-! For `DriftPlaneMap`, changes of coordinates of the Gaussian in L2257–2258. -/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker

namespace SigmaModel.DriftPlaneMap

theorem gaussian_map_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S A : Matrix ι ι ℝ) (hA : A * S * Aᵀ = S) :
    (Bg.gaussianCoords 0 S).map (fun z => A *ᵥ z) = Bg.gaussianCoords 0 S := by
  let L := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap
  have hL : (fun z : ι → ℝ => A *ᵥ z) ∘ WithLp.ofLp = WithLp.ofLp ∘ L := rfl
  unfold Bg.gaussianCoords
  rw [Measure.map_map (by fun_prop) (by fun_prop), hL,
    ← Measure.map_map (by fun_prop) L.continuous.measurable]
  congr 1
  simp only [WithLp.toLp_zero]
  by_cases hS : S.PosSemidef
  · simpa only [zero_add, map_zero, hA] using (Bg.GaussianAffineImage.proof
      (0 : EuclideanSpace ℝ ι) (0 : EuclideanSpace ℝ ι) S A hS)
  · rw [multivariateGaussian_of_not_posSemidef _ hS,
      Measure.map_dirac' L.continuous.measurable, map_zero]

theorem gaussian_map_kronecker {ι η : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype η] [DecidableEq η]
    (C A : Matrix ι ι ℝ) (B : Matrix η η ℝ) (hA : A * C * Aᵀ = C)
    (hB : B * Bᵀ = 1) :
    (Bg.gaussianCoords 0 (C ⊗ₖ (1 : Matrix η η ℝ))).map (fun z => (A ⊗ₖ B) *ᵥ z) =
      Bg.gaussianCoords 0 (C ⊗ₖ (1 : Matrix η η ℝ)) := by
  apply gaussian_map_matrix
  have ht : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl
  rw [ht, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hA, hB]

private theorem perm_mul_mul_transpose {X : Type*} [Fintype X] [DecidableEq X]
    (C : Matrix X X ℝ) (e : Equiv.Perm X) (h : ∀ x y, C (e x) (e y) = C x y) :
    e.permMatrix ℝ * C * (e.permMatrix ℝ)ᵀ = C := by
  apply Matrix.ext
  intro x y
  have hl (y : X) :
      (e.permMatrix ℝ * C) x y = C (e x) y :=
    congrFun (Matrix.permMatrix_mulVec (σ := e) (v := fun i => C i y)) x
  have hr :
      (e.permMatrix ℝ * C * (e.permMatrix ℝ)ᵀ) x y = (e.permMatrix ℝ * C) x (e y) := by
    rw [Matrix.transpose_permMatrix]
    exact congrFun
      (Matrix.vecMul_permMatrix (σ := e⁻¹) (v := fun j => (e.permMatrix ℝ * C) x j)) y
  rw [hr, hl, h]

theorem gaussian_map_site_rotation {d : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Matrix X X ℝ) (e : Equiv.Perm X) (R : Amb d ≃ₗᵢ[ℝ] Amb d)
    (hC : ∀ x y, C (e x) (e y) = C x y) :
    let S : Matrix (X × Fin d) (X × Fin d) ℝ :=
      fun x y => if x.2 = y.2 then C x.1 y.1 else 0
    (Bg.gaussianCoords 0 S).map
        (fun z p => R (WithLp.toLp 2 fun i => z (e p.1, i)) p.2) = Bg.gaussianCoords 0 S := by
  let S : Matrix (X × Fin d) (X × Fin d) ℝ := C ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
  let η := EuclideanSpace.basisFun (Fin d) ℝ
  let A := e.permMatrix ℝ
  let B := R.toLinearEquiv.toLinearMap.toMatrix η.toBasis η.toBasis
  have hB : B * Bᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp (R.toMatrix_mem_unitaryGroup η η)
  have hS :
      (fun x y : X × Fin d => if x.2 = y.2 then C x.1 y.1 else 0) = S := by
    funext x y
    change _ = C x.1 y.1 * (1 : Matrix (Fin d) (Fin d) ℝ) x.2 y.2
    rw [Matrix.one_apply]
    split_ifs <;> simp
  dsimp only
  rw [hS]
  have he (z : X × Fin d → ℝ) (p : X × Fin d) :
      ((A ⊗ₖ B) *ᵥ z) p = R (WithLp.toLp 2 fun i => z (e p.1, i)) p.2 := by
    let Z : Matrix (Fin d) X ℝ := fun i x => z (x, i)
    have hz : Matrix.vec Z = z := rfl
    rw [← hz, Matrix.kronecker_mulVec_vec, Matrix.transpose_permMatrix]
    change ((B * Z) * (e⁻¹).permMatrix ℝ) p.2 p.1 = _
    have hr := congrFun (Matrix.vecMul_permMatrix (σ := e⁻¹) (v := (B * Z) p.2)) p.1
    change ((B * Z) * (e⁻¹).permMatrix ℝ) p.2 p.1 = (B * Z) p.2 (e p.1) at hr
    rw [hr]
    exact congrFun (LinearMap.toMatrix_mulVec_repr η.toBasis η.toBasis
      R.toLinearEquiv.toLinearMap (WithLp.toLp 2 fun i => z (e p.1, i))) p.2
  rw [← funext fun z => funext (he z)]
  exact gaussian_map_kronecker C A B (perm_mul_mul_transpose C e hC) hB

theorem gaussian_integral_site_rotation {d : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Matrix X X ℝ) (e : Equiv.Perm X) (R : Amb d ≃ₗᵢ[ℝ] Amb d)
    (hC : ∀ x y, C (e x) (e y) = C x y) (f : (X × Fin d → ℝ) → ℝ) :
    let S : Matrix (X × Fin d) (X × Fin d) ℝ :=
      fun x y => if x.2 = y.2 then C x.1 y.1 else 0
    (∫ z, f (fun p => R (WithLp.toLp 2 fun i => z (e p.1, i)) p.2)
      ∂Bg.gaussianCoords 0 S) = ∫ z, f z ∂Bg.gaussianCoords 0 S := by
  let S : Matrix (X × Fin d) (X × Fin d) ℝ :=
    fun x y => if x.2 = y.2 then C x.1 y.1 else 0
  let τ (e : Equiv.Perm X) (R : Amb d ≃ₗᵢ[ℝ] Amb d) (z : X × Fin d → ℝ) (p : X × Fin d) :=
    R (WithLp.toLp 2 fun i => z (e p.1, i)) p.2
  have hcont (e : Equiv.Perm X) (R : Amb d ≃ₗᵢ[ℝ] Amb d) : Continuous (τ e R) := by
    apply continuous_pi
    intro p
    let l := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
    exact (EuclideanSpace.proj p.2).continuous.comp (R.continuous.comp
      (l.symm.continuous.comp (continuous_pi fun i => continuous_apply (e p.1, i))))
  let E : (X × Fin d → ℝ) ≃ᵐ (X × Fin d → ℝ) :=
    { toFun := τ e R
      invFun := τ e.symm R.symm
      left_inv := fun z => by
        funext p
        change R.symm (R (WithLp.toLp 2 fun i => z (e (e.symm p.1), i))) p.2 = _
        simp
      right_inv := fun z => by
        funext p
        change R (R.symm (WithLp.toLp 2 fun i => z (e.symm (e p.1), i))) p.2 = _
        simp
      measurable_toFun := (hcont e R).measurable
      measurable_invFun := (hcont e.symm R.symm).measurable }
  change (∫ z, f (E z) ∂Bg.gaussianCoords 0 S) = _
  have hE : (Bg.gaussianCoords 0 S).map E = Bg.gaussianCoords 0 S :=
    gaussian_map_site_rotation C e R hC
  rw [← integral_map_equiv E f, hE]

end SigmaModel.DriftPlaneMap
