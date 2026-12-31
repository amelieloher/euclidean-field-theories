module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Ring

/-!
# Wick generating function under a Gaussian posterior

The generating-function identity at paper line 3712.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace ProbabilityTheory

namespace Phi44.Proofs.Cum

theorem integral_exp_inner_multivariateGaussian {X : Type*} [Fintype X] [DecidableEq X]
    (G : Matrix X X ℝ) (hG : G.PosSemidef) (a f : EuclideanSpace ℝ X) :
    (∫ x, Real.exp ⟪f, x⟫ ∂multivariateGaussian a G) =
      Real.exp (⟪f, a⟫ + (f ⬝ᵥ (G *ᵥ f)) / 2) := by
  let L : EuclideanSpace ℝ X →L[ℝ] ℝ := innerSL ℝ f
  let μ := multivariateGaussian a G
  have hm : (∫ x, L x ∂μ) = L a := by
    rw [L.integral_comp_comm IsGaussian.integrable_fun_id]
    simp [μ]
  have hv : Var[L; μ] = f ⬝ᵥ (G *ᵥ f) := by
    rw [← covariance_self L.continuous.aemeasurable]
    calc
      _ = covarianceBilin μ f f :=
        (covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id f f).symm
      _ = _ := covarianceBilin_multivariateGaussian hG f f
  have hnonneg : 0 ≤ f ⬝ᵥ (G *ᵥ f) := hv ▸ variance_nonneg _ _
  have hLaw : HasLaw L (gaussianReal (L a) (f ⬝ᵥ (G *ᵥ f)).toNNReal) μ := by
    exact ⟨L.continuous.aemeasurable, by rw [IsGaussian.map_eq_gaussianReal, hm, hv]⟩
  have h := mgf_gaussianReal hLaw 1
  simpa [mgf, L, μ, Real.coe_toNNReal _ hnonneg] using h

/-- Under a Gaussian posterior with mean `J z` and covariance `G`, the Wick
generating function with covariance `C = G + J D Jᵀ` becomes the Wick
generating function at `z` with covariance `D` and source `Jᵀ f`. -/
theorem integral_wick_generator_posterior {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (G C : Matrix X X ℝ) (D : Matrix Y Y ℝ) (J : Matrix X Y ℝ)
    (hG : G.PosSemidef) (hC : C = G + J * D * Jᵀ) (z : Y → ℝ) (f : EuclideanSpace ℝ X) :
    (∫ x, Real.exp (⟪f, x⟫ - (f ⬝ᵥ (C *ᵥ f)) / 2)
      ∂multivariateGaussian (WithLp.toLp 2 (J *ᵥ z)) G) =
      Real.exp ((Jᵀ *ᵥ f) ⬝ᵥ z - ((Jᵀ *ᵥ f) ⬝ᵥ (D *ᵥ (Jᵀ *ᵥ f))) / 2) := by
  have hex (x : EuclideanSpace ℝ X) :
      Real.exp (⟪f, x⟫ - (f ⬝ᵥ (C *ᵥ f)) / 2) =
        Real.exp (-(f ⬝ᵥ (C *ᵥ f)) / 2) * Real.exp ⟪f, x⟫ := by
    rw [sub_eq_neg_add, Real.exp_add, neg_div]
  simp_rw [hex]
  rw [integral_const_mul, integral_exp_inner_multivariateGaussian _ hG, ← Real.exp_add]
  have hm : ⟪f, WithLp.toLp 2 (J *ᵥ z)⟫ = (Jᵀ *ᵥ f) ⬝ᵥ z := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    change (J *ᵥ z) ⬝ᵥ f = _
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rfl
  have hbilin : f ⬝ᵥ (C *ᵥ f) =
      f ⬝ᵥ (G *ᵥ f) + (Jᵀ *ᵥ f) ⬝ᵥ (D *ᵥ (Jᵀ *ᵥ f)) := by
    rw [hC, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [hm, hbilin]
  congr 1
  ring

end Phi44.Proofs.Cum
