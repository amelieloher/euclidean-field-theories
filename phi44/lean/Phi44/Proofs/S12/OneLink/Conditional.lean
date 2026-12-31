module

public import Phi44.Proofs.S12.OneLink.Potential
public import Phi44.Defs.S7b.ConditionalLaw
public import Phi44.Proofs.S7.Coercive.Forms
public import Phi44.Proofs.S7b.Calc.Image
import Phi44.Proofs.S7b.Mix.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The potential of the conditional law (paper lines 1233–1238, 3906)

Facts on `W = V(φ) + ½|Tφ - φ'|²` for a smooth `V` with bounded higher derivatives: its second derivative is `V'' + T*T`
(`oneLink_hessian_cond`), its higher derivatives are bounded, and a coercivity bound for `V'' + T*T` is a lower bound of the
Hessian of `W` (`HessianGE`).
-/

open Finset
open scoped ContDiff Matrix

namespace Phi44.Proofs

section Cond

variable {b N' : ℕ} [NeZero b] [NeZero N']

public theorem oneLink_cond_eq_pot (V : TorusField (b * N') → ℝ) (φ' : TorusField N') :
    conditionalPotential b V φ' = fun φ => oneLinkPot V (blockAvg b N') (φ', φ) := rfl

/-- The derivative of the conditional potential in a fine direction `x` is the slice of the derivative of the pair
potential. -/
public theorem oneLink_cond_partial {V : TorusField (b * N') → ℝ} (hV : ContDiff ℝ ∞ V) (φ' : TorusField N')
    (x : TorusSite (b * N')) :
    sitePartial x (conditionalPotential b V φ') =
      fun ψ => oneLinkDir (oneLinkPot V (blockAvg b N')) (oneLinkFieldDir x) (φ', ψ) := by
  rw [oneLink_cond_eq_pot]
  exact sitePartial_slice_fun ((oneLinkPot_contDiff hV _).differentiable (by simp)) φ' x

/-- `W'' = V'' + T*T` (paper line 1238). -/
public theorem oneLink_hessian_cond {V : TorusField (b * N') → ℝ} (hV : ContDiff ℝ ∞ V) (φ' : TorusField N')
    (a x : TorusSite (b * N')) (φ : TorusField (b * N')) :
    sitePartial a (sitePartial x (conditionalPotential b V φ')) φ =
      hessian V φ a x + ((blockAvg b N')ᵀ * blockAvg b N') a x := by
  have hP := oneLinkPot_contDiff hV (blockAvg b N')
  have hd : Differentiable ℝ (oneLinkDir (oneLinkPot V (blockAvg b N')) (oneLinkFieldDir x)) :=
    (oneLinkDir_contDiff hP _).differentiable (by simp)
  rw [oneLink_cond_partial hV, sitePartial_slice hd, oneLinkPot_dir2 hV]
  simp only [oneLinkFieldDir, Pi.zero_apply, sub_zero]
  have h1 : oneLinkDir (oneLinkDir V (Pi.single x 1)) (Pi.single a 1) φ = hessian V φ a x := by
    rw [← oneLinkDir_two_eq hV]
    simp only [hessian, derivEntry, Matrix.of_apply]
    congr 1
    funext i; fin_cases i <;> rfl
  rw [h1]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec_single_one]
  exact Finset.sum_congr rfl fun y _ => rfl

public theorem oneLink_hessianGE_cond {V : TorusField (b * N') → ℝ} (hV : ContDiff ℝ ∞ V) {c : ℝ} (cH : ℝ)
    (hc : c ≤ cH * ((b : ℝ) ^ 2)⁻¹) (hcH : 0 ≤ cH)
    (hco : ∀ φ f : TorusField (b * N'), cH * (f ⬝ᵥ ((-laplacian (b * N') +
            ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)) *ᵥ f)) ≤
        f ⬝ᵥ ((hessian V φ + (blockAvg b N')ᵀ * blockAvg b N') *ᵥ f)) (φ' : TorusField N') :
    HessianGE c (conditionalPotential b V φ') := by
  intro φ f
  have hlap := coercive_laplacian_nonneg f
  have h1 : f ⬝ᵥ ((-laplacian (b * N') + ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)) *ᵥ f)
      = coerciveQ (-laplacian (b * N')) f + ((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2 := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
    simp [coerciveQ, dotProduct, sq]
  have h2 : ∑ x, ∑ x', f x * sitePartial x (sitePartial x' (conditionalPotential b V φ')) φ * f x' =
      f ⬝ᵥ ((hessian V φ + (blockAvg b N')ᵀ * blockAvg b N') *ᵥ f) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.add_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [oneLink_hessian_cond hV]
    ring
  rw [h2]
  have := hco φ f
  rw [h1] at this
  have hs : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : cH * (coerciveQ (-laplacian (b * N')) f + ((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2) =
      cH * coerciveQ (-laplacian (b * N')) f + (cH * ((b : ℝ) ^ 2)⁻¹) * ∑ x, f x ^ 2 := by ring
  rw [e] at this
  linarith [mul_nonneg hcH hlap, mul_le_mul_of_nonneg_right hc hs]

end Cond

end Phi44.Proofs
