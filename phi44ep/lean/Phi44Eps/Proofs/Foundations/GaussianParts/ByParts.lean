module

public import Phi44Eps.Statements.Foundations.FndB.GaussianFields
public import Phi44Eps.Proofs.Foundations.GaussianParts.Standard
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Gaussian integration by parts

`GaussianByParts.Stmt` (paper `paper/phi44eps.tex`, lines 6371 and 7327): `E[⟨a,ζ⟩ F(ζ)] = E[⟨S a, ∂F(ζ)⟩]`. With `ζ = √S w` and `b = √S a` this is the formula for the standard law, the function `F(√S ·)` and
the direction `b`, because `√S b = S a`.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder

namespace Phi44Eps.Proofs

namespace GaussianParts

/-- `⟨v, ∂F⟩` is the derivative in the direction `v`. -/
public theorem dotProduct_spinGradient {X : Type*} [Fintype X] [DecidableEq X] (F : (X → ℝ) → ℝ) (z v : X → ℝ) : v ⬝ᵥ spinGradient F z = fderiv ℝ F z v := by
  have h := LinearMap.pi_apply_eq_sum_univ (fderiv ℝ F z).toLinearMap v
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h.symm
  rw [smul_eq_mul, spinGradient, show (Pi.single x 1 : X → ℝ) = fun y => if x = y then 1 else 0 from funext fun y => by simp [Pi.single_apply, eq_comm]]
  rfl

/-- `⟨√S a, w⟩ = ⟨a, √S w⟩`. -/
public theorem sqrt_dotProduct {X : Type*} [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) (a w : X → ℝ) : (CFC.sqrt S *ᵥ a) ⬝ᵥ w = a ⬝ᵥ (CFC.sqrt S *ᵥ w) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, sqrt_transpose, dotProduct_comm]

public theorem sqrt_mulVec_sqrt {X : Type*} [Fintype X] [DecidableEq X] {S : Matrix X X ℝ} (hS : S.PosSemidef) (a : X → ℝ) : CFC.sqrt S *ᵥ (CFC.sqrt S *ᵥ a) = S *ᵥ a := by
  rw [mulVec_mulVec, sqrt_mul_sqrt hS]

end GaussianParts

open GaussianParts

/-- **Gaussian integration by parts.** -/
public theorem gaussianByParts : GaussianByParts.Stmt := by
  intro X _ _ S a F hS hF hF₂ hD₂
  have hi : Integrable (fun z => (a ⬝ᵥ z) * F z) (centredGaussian S) := (memLp_dotProduct S a).integrable_mul hF₂
  refine ⟨hi, ?_⟩
  have hFi := hF₂.integrable one_le_two
  have hDi := hD₂.integrable one_le_two
  have hR := (measurable_mulVec (CFC.sqrt S)).aemeasurable (μ := stdG X)
  let L : (X → ℝ) →L[ℝ] (X → ℝ) := (Matrix.toLin' (CFC.sqrt S)).toContinuousLinearMap
  have hL (w : X → ℝ) : L w = CFC.sqrt S *ᵥ w := rfl
  have hd (w : X → ℝ) : HasFDerivAt (fun w => F (CFC.sqrt S *ᵥ w)) ((fderiv ℝ F (CFC.sqrt S *ᵥ w)).comp L) w :=
    (hF.differentiable one_ne_zero (L w)).hasFDerivAt.comp w L.hasFDerivAt
  have hb (w : X → ℝ) : fderiv ℝ (fun w => F (CFC.sqrt S *ᵥ w)) w (CFC.sqrt S *ᵥ a) = (S *ᵥ a) ⬝ᵥ spinGradient F (CFC.sqrt S *ᵥ w) := by
    rw [(hd w).fderiv, ContinuousLinearMap.comp_apply, hL, sqrt_mulVec_sqrt hS, dotProduct_spinGradient]
  rw [centredGaussian_eq_map] at hi hFi hDi ⊢
  rw [integral_map hR hi.aestronglyMeasurable, integral_map hR hDi.aestronglyMeasurable]
  have hp := stdG_byParts (CFC.sqrt S *ᵥ a) (fun w => F (CFC.sqrt S *ᵥ w)) (fun w => (hd w).differentiableAt) (hFi.comp_aemeasurable hR)
    (by simp only [sqrt_dotProduct]; exact hi.comp_aemeasurable hR) (by simp only [hb]; exact hDi.comp_aemeasurable hR)
  simpa only [hb, sqrt_dotProduct] using hp

end Phi44Eps.Proofs
