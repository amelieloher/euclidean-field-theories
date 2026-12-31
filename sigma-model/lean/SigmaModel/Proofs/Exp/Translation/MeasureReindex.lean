module

public import SigmaModel.Proofs.Bg.Gauss.Measure.Affine
public import SigmaModel.Defs.Exp.Step

/-! Reindexing the finite product and Gaussian laws in WeightTranslation (L1481–L1486, L1752). -/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace SigmaModel.ExpTranslation

variable {I J : Type} [Fintype I] [Fintype J]

theorem productUnif_reindex {n : ℕ} (hn : 0 < n) (e : I ≃ J) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : J => Sph n) e)
      (productUnif I n) (productUnif J n) := by
  have := isProbabilityMeasure_sphUnif hn
  exact measurePreserving_piCongrLeft (fun _ : J => sphUnif n) e

theorem gaussianCoords_reindex [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (P : Matrix I I ℝ) :
    (Bg.gaussianCoords 0 P).map (fun z : I → ℝ => z ∘ e.symm) =
      Bg.gaussianCoords 0 (P.submatrix e.symm e.symm) := by
  classical
  let A : Matrix J I ℝ := Matrix.of fun j i => if i = e.symm j then 1 else 0
  have hA (z : I → ℝ) : A *ᵥ z = z ∘ e.symm := by
    funext j
    simp [Matrix.mulVec, dotProduct, A]
  have hP : A * P * Aᵀ = P.submatrix e.symm e.symm := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, A,
      Matrix.of_apply, ite_mul,
      mul_ite, one_mul, zero_mul, mul_one, mul_zero]
    simp
  by_cases hp : P.PosSemidef
  · let L := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap
    have h := Bg.GaussianAffineImage.proof (0 : EuclideanSpace ℝ I) 0 P A hp
    change (multivariateGaussian 0 P).map (fun z => 0 + L z) =
      multivariateGaussian (0 + L 0) (A * P * Aᵀ) at h
    simp only [zero_add, map_zero, hP] at h
    have hE : Measurable (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) := by fun_prop
    have hE' : Measurable (WithLp.ofLp : EuclideanSpace ℝ J → J → ℝ) := by fun_prop
    have hL : Measurable (fun z : I → ℝ => z ∘ e.symm) := by
      apply Measurable.of_eval
      intro j
      exact measurable_pi_apply _
    unfold Bg.gaussianCoords
    rw [Measure.map_map hL hE]
    have he : (fun z : I → ℝ => z ∘ e.symm) ∘ WithLp.ofLp =
        WithLp.ofLp ∘ L := by
      funext z
      exact (hA (WithLp.ofLp z)).symm
    rw [he, ← Measure.map_map hE' L.continuous.measurable]
    change Measure.map WithLp.ofLp ((multivariateGaussian 0 P).map (fun z => L z)) =
      Measure.map WithLp.ofLp (multivariateGaussian 0 (P.submatrix e.symm e.symm))
    rw [h]
  · have hp' : ¬ (P.submatrix e.symm e.symm).PosSemidef :=
      fun h => hp ((Matrix.posSemidef_submatrix_equiv e.symm).1 h)
    unfold Bg.gaussianCoords
    rw [multivariateGaussian_of_not_posSemidef _ hp,
      multivariateGaussian_of_not_posSemidef _ hp']
    simp only [Measure.map_dirac]
    rfl

end SigmaModel.ExpTranslation
