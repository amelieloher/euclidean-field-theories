module

public import SigmaModel.Statements.Bg.Gauss.GaussianMeasure

/-!
# GaussianAffineImage

The affine Gaussian image used at L1114, L1202 and L1333.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

namespace SigmaModel.Bg

theorem GaussianAffineImage.proof : GaussianAffineImage.Stmt := by
  intro ι κ _ _ _ _ m b S A hS
  dsimp only
  let L := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap
  let T := (Matrix.toEuclideanLin (𝕜 := ℝ) Aᵀ).toContinuousLinearMap
  change (multivariateGaussian m S).map (fun x => b + L x) = _
  have hm : (A * S * Aᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A
  have hadd : (fun x => b + L x) = (fun y => b + y) ∘ L := rfl
  have hin (x : EuclideanSpace ℝ ι) (t : EuclideanSpace ℝ κ) :
      ⟪L x, t⟫ = ⟪x, T t⟫ := by
    simpa [PiLp.inner_apply, L, T, dotProduct, mul_comm] using
      (dotProduct_transpose_mulVec A x.ofLp t.ofLp).symm
  apply Measure.ext_of_charFun
  funext t
  rw [hadd, ← Measure.map_map (by fun_prop) L.continuous.measurable,
    charFun_map_const_add, charFun_multivariateGaussian hm]
  have hmap : charFun ((multivariateGaussian m S).map L) t =
      charFun (multivariateGaussian m S) (T t) := by
    rw [charFun_apply, charFun_apply, integral_map L.continuous.aemeasurable (by fun_prop)]
    simp only [hin]
  rw [hmap, charFun_multivariateGaussian hS, ← Complex.exp_add]
  have hquad : (T t).ofLp ⬝ᵥ (S *ᵥ (T t).ofLp) = t.ofLp ⬝ᵥ ((A * S * Aᵀ) *ᵥ t.ofLp) := by
    change (Aᵀ *ᵥ t.ofLp) ⬝ᵥ (S *ᵥ (Aᵀ *ᵥ t.ofLp)) = _
    rw [dotProduct_comm, dotProduct_transpose_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [hquad, inner_add_right, real_inner_comm m (T t), ← hin, real_inner_comm t (L m),
    real_inner_comm t b]
  push_cast
  congr 1
  ring

end SigmaModel.Bg
