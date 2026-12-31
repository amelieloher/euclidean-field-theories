module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Resolvent and semigroup of `D*D` from the graph of `D`

`G` is a closed subspace of `H₁ × H₂`, thought of as the graph of a closed operator `D`. The bounded
operator `(1 + D*D)⁻¹` is the compression to `H₁` of the orthogonal projection onto `G`: if
`(u, Du)` is the projection of `(f, 0)`, then `(f - u, -Du)` is orthogonal to `G`, which says
`Du ∈ Dom D*` and `f - u = D*Du`. The semigroup `e^{-tD*D}` is a continuous function of this bounded
operator. So the spin diffusion (paper, L225) needs no theory of unbounded operators in its definition.
-/

@[expose] public section

namespace SigmaModel

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- The inclusion `f ↦ (f, 0)`. -/
noncomputable def inlL2 (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] : H₁ →L[ℂ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap ∘L ContinuousLinearMap.inl ℂ H₁ H₂

/-- `(1 + D*D)⁻¹` for the operator `D` with graph `G`. -/
noncomputable def graphResolvent (G : Submodule ℂ (WithLp 2 (H₁ × H₂))) [G.HasOrthogonalProjection] :
    H₁ →L[ℂ] H₁ :=
  WithLp.fstL 2 ℂ H₁ H₂ ∘L G.starProjection ∘L inlL2 H₁ H₂

/-- `e^{-t(1/s - 1)}` for `s > 0`, and `0` for `s ≤ 0`: the multiplier which turns `(1 + D*D)⁻¹` into
`e^{-tD*D}`. It is continuous on `[0,1]` for `t > 0`. -/
noncomputable def heatSymbol (t s : ℝ) : ℝ := if 0 < s then Real.exp (-t * (s⁻¹ - 1)) else 0

/-- `e^{-tD*D}` for the operator `D` with graph `G`; the identity for `t ≤ 0`. -/
noncomputable def graphHeat (G : Submodule ℂ (WithLp 2 (H₁ × H₂))) [G.HasOrthogonalProjection] (t : ℝ) :
    H₁ →L[ℂ] H₁ :=
  if 0 < t then cfc (heatSymbol t) (graphResolvent G) else 1

end SigmaModel
