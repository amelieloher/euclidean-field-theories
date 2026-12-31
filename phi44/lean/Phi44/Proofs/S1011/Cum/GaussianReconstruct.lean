module

public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Defs.S7.ReferenceLaw
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Reconstructing the fine Gaussian marginal

Integrating the translated centered posterior against the coarse
Gaussian gives the fine marginal by the covariance identity (e.reverse).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

namespace Phi44.Proofs.Cum

private theorem dual_dot {X : Type*} [Fintype X] [DecidableEq X] (L : StrongDual ℝ (X → ℝ))
    (x : X → ℝ) :
    L x = (fun i => L (Pi.single i 1)) ⬝ᵥ x := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (Pi.single i (x i) : X → ℝ) = x i • Pi.single i 1 by
    ext j
    by_cases h : j = i <;> simp [h]]
  rw [map_smul, smul_eq_mul, mul_comm]

private theorem centered_gaussian_char {X : Type*} [Fintype X] [DecidableEq X]
    (S : Matrix X X ℝ) (hS : S.PosSemidef) (L : StrongDual ℝ (X → ℝ)) (f : X → ℝ)
    (hf : ∀ x, L x = f ⬝ᵥ x) :
    charFunDual ((multivariateGaussian 0 S).map WithLp.ofLp) L =
      Complex.exp (-((f ⬝ᵥ (S *ᵥ f) : ℝ) : ℂ) / 2) := by
  have he (x : EuclideanSpace ℝ X) : L (WithLp.ofLp x) = ⟪x, WithLp.toLp 2 f⟫ := by
    rw [hf, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  rw [charFunDual_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [he]
  rw [← charFun_apply, charFun_multivariateGaussian hS]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]

/-- Adding an independent centered Gaussian to a linear image of
another reconstructs the covariance sum. -/
theorem gaussian_field_reconstruct {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (Γ : Matrix X X ℝ) (D : Matrix Y Y ℝ) (J : Matrix X Y ℝ) (C : Matrix X X ℝ)
    (hΓ : Γ.PosSemidef) (hD : D.PosSemidef) (hC : C.PosSemidef)
    (he : C = Γ + J * D * Jᵀ) :
    (((multivariateGaussian 0 D).map WithLp.ofLp).prod
      ((multivariateGaussian 0 Γ).map WithLp.ofLp)).map
      (fun p : (Y → ℝ) × (X → ℝ) => p.2 + J *ᵥ p.1) =
        (multivariateGaussian 0 C).map WithLp.ofLp := by
  let L : ((Y → ℝ) × (X → ℝ)) →L[ℝ] (X → ℝ) :=
    J.mulVecLin.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _) + ContinuousLinearMap.snd ℝ _ _
  have hL (p : (Y → ℝ) × (X → ℝ)) : L p = p.2 + J *ᵥ p.1 := add_comm _ _
  simp_rw [← hL]
  apply Measure.ext_of_charFunDual
  funext l
  let f (i : X) := l (Pi.single i 1)
  have hf (x : X → ℝ) : l x = f ⬝ᵥ x := dual_dot l x
  have hleft (y : Y → ℝ) :
      ((l.comp L).comp (ContinuousLinearMap.inl ℝ _ _)) y = (Jᵀ *ᵥ f) ⬝ᵥ y := by
    change l (L (y, 0)) = _
    rw [hL, zero_add, hf, dotProduct_comm (Jᵀ *ᵥ f)]
    exact (Matrix.dotProduct_transpose_mulVec J y f).symm
  have hright (x : X → ℝ) :
      ((l.comp L).comp (ContinuousLinearMap.inr ℝ _ _)) x = f ⬝ᵥ x := by
    change l (L (0, x)) = _
    rw [hL, Matrix.mulVec_zero, add_zero, hf]
  rw [charFunDual_map, charFunDual_prod, centered_gaussian_char D hD _ _ hleft,
    centered_gaussian_char Γ hΓ _ _ hright, centered_gaussian_char C hC _ _ hf, ← Complex.exp_add]
  have hq : (Jᵀ *ᵥ f) ⬝ᵥ (D *ᵥ (Jᵀ *ᵥ f)) = f ⬝ᵥ ((J * D * Jᵀ) *ᵥ f) := by
    rw [dotProduct_comm (Jᵀ *ᵥ f), Matrix.dotProduct_transpose_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hq]
  have hc : f ⬝ᵥ (C *ᵥ f) = f ⬝ᵥ (Γ *ᵥ f) + f ⬝ᵥ ((J * D * Jᵀ) *ᵥ f) := by
    rw [he, Matrix.add_mulVec, dotProduct_add]
  rw [hc]
  push_cast
  congr 1
  ring

end Phi44.Proofs.Cum
