module

public import SigmaModel.Defs.FormCalc.Hodge
public import SigmaModel.Statements.Bg.Oper.HilbertResidual
public import SigmaModel.Statements.Bg.Oper.Spectrum

/-!
# b.hodge, the part in Hilbert spaces

A complex `H₀ → H₁ → H₂ → H₃` of closed densely defined operators with `D₁ D₀ = 0`. The operator
`ℋ₁ = D₀ D₀* + D₁* D₁` is given by the closed form with graph `jointGraph ℂ G₀ G₁`, and the calculus
of `Bg.Spectrum` applies to it. No form on the sphere occurs here. With the closed form complex of
`Bg.ExtGraphClosed` these statements give `D e^{-tℒ} = e^{-tℋ₁} D` (L228–L241, L7400–L7407),
`m(ℋ_{p-1}) δ = δ m(ℋ_p)` for the filters of L4736, and the resolvent identities of p.cost.forms/i,
iii and e.mass.pairing (L4725–L4749, L6272–L6276). Users: b.hodge, l.range.wave, l.scr.wave,
p.range.heat/i, e.field.score, u.s1719.corr-limit.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

universe u v w

open FormCalc Spectrum

/-- The projection `minPair` solves the residual equations at penalty one, and its square is the
minimum. So `Bg.ResidualValue`, `Bg.ResidualSquares` and `Bg.ResidualScore` apply to it. -/
def MinPairResidual.Stmt : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (F : Type w) [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (G : Submodule 𝕜 (WithLp 2 (E × F))) [G.HasOrthogonalProjection] (U : E),
    HilbertResidual.IsResidual G 1 U (minPair G U).fst (minPair G U).snd ∧
    SolvesGraphForm G 1 U (minPair G U) ∧
    ‖minPair G U‖ ^ 2 = HilbertResidual.cost G 1 U ∧
    ‖minPair G U‖ ^ 2 = RCLike.re ⟪U, (minPair G U).fst⟫_𝕜

/-- The joint graph of `D₀*` and `D₁` is closed, single-valued and densely defined. For the density
split along the closed kernel of `D₁`: its complement lies in the kernel of `D₀*`. -/
def HilbertComplexClosed.Stmt : Prop :=
  ∀ (H₀ H₁ H₂ : Type u) [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (G₀ : Submodule ℂ (WithLp 2 (H₀ × H₁))) (G₁ : Submodule ℂ (WithLp 2 (H₁ × H₂))),
    IsClosedGraph G₀ → IsClosedGraph G₁ →
    (∀ (u : H₀) (v : H₁), WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (v, (0 : H₂)) ∈ G₁) →
    IsClosedGraph (E := H₁) (F := WithLp 2 (H₀ × H₂)) (jointGraph ℂ G₀ G₁)

/-- The bottom of the complex: functions of `D₀* D₀` and of `ℋ₁` are intertwined by `D₀`, and by its
adjoint. For the resolvent this is `HodgeResolventParts`. The other symbols follow by polynomials in
the resolvent and bounded pointwise limits, as in `Bg.SpectrumUniqueness`. -/
def HilbertComplexBottom.Stmt : Prop :=
  ∀ (H₀ H₁ H₂ : Type u) [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (G₀ : Submodule ℂ (WithLp 2 (H₀ × H₁))) (G₁ : Submodule ℂ (WithLp 2 (H₁ × H₂))),
    (∀ (u : H₀) (v : H₁), WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (v, (0 : H₂)) ∈ G₁) →
    ∀ P₀ P₁, IsFormCalculus G₀ P₀ →
      IsFormCalculus (E := H₁) (F := WithLp 2 (H₀ × H₂)) (jointGraph ℂ G₀ G₁) P₁ →
    ∀ m, IsSymbol m →
      (∀ (u : H₀) (v : H₁), WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (P₀ m u, P₁ m v) ∈ G₀) ∧
      ∀ (v : H₁) (u : H₀), GraphAdjoint G₀ v u → GraphAdjoint G₀ (P₁ m v) (P₀ m u)

/-- The middle of the complex: functions of `ℋ₁` and `ℋ₂` are intertwined by `D₁` and its
adjoint. `D₁` must be closed: the two joint graphs can be closed for a central operator which is
not, and then `P₁ m` can leave its domain. -/
def HilbertComplexMiddle.Stmt : Prop :=
  ∀ (H₀ H₁ H₂ H₃ : Type u) [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    (G₀ : Submodule ℂ (WithLp 2 (H₀ × H₁))) (G₁ : Submodule ℂ (WithLp 2 (H₁ × H₂)))
    (G₂ : Submodule ℂ (WithLp 2 (H₂ × H₃))), IsClosedGraph G₁ →
    (∀ (u : H₀) (v : H₁), WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (v, (0 : H₂)) ∈ G₁) →
    (∀ (u : H₁) (v : H₂), WithLp.toLp 2 (u, v) ∈ G₁ → WithLp.toLp 2 (v, (0 : H₃)) ∈ G₂) →
    ∀ P₁ P₂,
      IsFormCalculus (E := H₁) (F := WithLp 2 (H₀ × H₂)) (jointGraph ℂ G₀ G₁) P₁ →
      IsFormCalculus (E := H₂) (F := WithLp 2 (H₁ × H₃)) (jointGraph ℂ G₁ G₂) P₂ →
    ∀ m, IsSymbol m →
      (∀ (u : H₁) (v : H₂), WithLp.toLp 2 (u, v) ∈ G₁ → WithLp.toLp 2 (P₁ m u, P₂ m v) ∈ G₁) ∧
      ∀ (v : H₂) (u : H₁), GraphAdjoint G₁ v u → GraphAdjoint G₁ (P₂ m v) (P₁ m u)

/-- The Hodge resolvent and the resolvents of its two parts. On the kernel of `D₀*` it is the
resolvent of `D₁* D₁`; this gives p.cost.forms/iii on the torus, where `δ U_A = 0` (L4737–L4749).
For every field the component `D₁ (1 + ℋ₁)⁻¹ U` is that of `(1 + D₁* D₁)⁻¹ U`. On an exact field `D₀
u` it is `D₀ (1 + D₀* D₀)⁻¹ u`, as in e.mass.pairing (L6272–L6276). -/
def HodgeResolventParts.Stmt : Prop :=
  ∀ (𝕜 : Type v) [RCLike 𝕜] (H₀ H₁ H₂ : Type u)
    [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (G₀ : Submodule 𝕜 (WithLp 2 (H₀ × H₁))) (G₁ : Submodule 𝕜 (WithLp 2 (H₁ × H₂)))
    [G₀.HasOrthogonalProjection] [G₁.HasOrthogonalProjection]
    [(jointGraph 𝕜 G₀ G₁).HasOrthogonalProjection],
    (∀ (u : H₀) (v : H₁), WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (v, (0 : H₂)) ∈ G₁) →
    (∀ T : H₂, WithLp.toLp 2 ((0 : H₁), T) ∈ G₁ → T = 0) →
    Dense {u : H₀ | ∃ v : H₁, WithLp.toLp 2 (u, v) ∈ G₀} →
    let mj : H₁ → WithLp 2 (H₁ × WithLp 2 (H₀ × H₂)) :=
      minPair (E := H₁) (F := WithLp 2 (H₀ × H₂)) (jointGraph 𝕜 G₀ G₁)
    (∀ U : H₁, GraphAdjoint G₀ U 0 → mj U =
      WithLp.toLp 2 ((minPair G₁ U).fst, WithLp.toLp 2 (0, (minPair G₁ U).snd))) ∧
    (∀ U : H₁, (mj U).snd.snd = (minPair G₁ U).snd) ∧
    ∀ (u : H₀) (v : H₁), WithLp.toLp 2 (u, v) ∈ G₀ →
      WithLp.toLp 2 ((minPair G₀ u).fst, (mj v).fst) ∈ G₀ ∧
      (mj v).snd = WithLp.toLp 2 (u - (minPair G₀ u).fst, 0)

end SigmaModel.Bg
