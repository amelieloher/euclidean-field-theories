module

public import SigmaModel.Statements.Stiff.RegularJets
public import SigmaModel.Statements.Stiff.GaussianParts

/-!
# p.grad.regular, Step 4: the parts of RegularScaledTaylor
P2:L2708–2716. The derivatives at the pole in the pole chart, the two polynomials with their
coefficient sums, the quadratic form, the moments of the scaled law, and the remainder.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped ContDiff Matrix ENNReal NNReal

namespace SigmaModel

noncomputable section

/-- P2:L2708–2714. Mixed derivatives through order eight of the part without the area terms, with
the coarse field at the pole and at every value of the fine coordinates. Composition of
`RegularPotentialJets` at the constant field with the pole chart at each coarse site. -/
def PoleCoreJets.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ c B a : ℝ, 0 < c → 0 < B → 0 < a →
  ∀ trunc : PassProfile (1/32) (1/16),
  ∃ rate : ℝ, 0 < rate ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) →
  ∃ C τ₀ : ℝ, 0 < C ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
  ∀ g : Grid, g.L = L → g.Legal → ∀ D : ConditionalData g d, IsBump D.φ → D.trunc = trunc →
    0 < D.tests.τ → D.tests.τ ≤ τ₀ → (D.tests.τ^2)⁻¹ ≤ D.b →
    D.Precision c B a → IsQuadratic c B csp D.incoming.K →
    ∀ M' p : ℝ, 0 < M' → StepRegular D.tests.τ csp D.b M M' p D.incoming.U D.incoming.K →
    let F := fun (θ : g.Y × Fin d → ℝ) z => D.poleCore (coordField θ) z
    ∀ z : EuclidCoords g.X d, ContDiffAt ℝ ∞ (Function.uncurry F) (0, z) ∧
      ∀ (J : List (g.Y × Fin d)) (C' : List (EuclidCoord g.X d)), 1 ≤ J.length + C'.length →
        J.length + C'.length ≤ 8 →
        let ls : List (g.X ⊕ g.Y) := J.map (fun k => .inr k.1) ++ C'.map fun k => .inl k.1
        ∀ x₁ ∈ ls, ∀ x₂ ∈ ls,
          |euclidJet F J C' 0 z| ≤ C * cutLoss D.tests.τ z ls.get *
            siteWeight rate z (blockLabel g x₁) *
              Real.exp (-rate * siteDist (blockLabel g x₁) (blockLabel g x₂))

/-- P2:L2712–2716. The terms of degree four and six are polynomials, and the coefficient sums of
their derivatives in one coordinate or in one to six external variables are bounded uniformly in
the volume, by the decay in the diameter. The term of degree seven vanishes by reflection, like
the other odd ones in `RegularChartIdentity`. Source: `PoleCoreJets` at z = 0. -/
def PolePolynomials.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ c B a : ℝ, 0 < c → 0 < B → 0 < a →
  ∀ trunc : PassProfile (1/32) (1/16),
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) →
  ∃ Λ τ₀ : ℝ, 0 < Λ ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
  ∀ g : Grid, g.L = L → g.Legal → ∀ D : ConditionalData g d, IsBump D.φ → D.trunc = trunc →
    0 < D.tests.τ → D.tests.τ ≤ τ₀ → (D.tests.τ^2)⁻¹ ≤ D.b →
    D.Precision c B a → IsQuadratic c B csp D.incoming.K →
    ∀ M' p : ℝ, 0 < M' → StepRegular D.tests.τ csp D.b M M' p D.incoming.U D.incoming.K →
    (∀ v z, D.coreTerm 7 v z = 0) ∧
    ∃ P₂ P₄ : MvPolynomial ((g.Y × Fin d) ⊕ EuclidCoord g.X d) ℝ,
      P₂.totalDegree ≤ 4 ∧ P₄.totalDegree ≤ 6 ∧
      (∀ θ y, D.actionTerms (coordField θ) y =
        (MvPolynomial.eval (Sum.elim θ y) P₂, MvPolynomial.eval (Sum.elim θ y) P₄)) ∧
      ∀ (J : List (g.Y × Fin d)) (C : List (EuclidCoord g.X d)),
        (J = [] ∧ C.length = 1) ∨ (C = [] ∧ 1 ≤ J.length ∧ J.length ≤ 6) →
        coefficientSum (polynomialJet P₂ J C) ≤ Λ ∧ coefficientSum (polynomialJet P₄ J C) ≤ Λ

/-- P2:L2708, L2724. The quadratic form in all components is positive, its inverse is the
covariance, and the absolute row sums are bounded by the decay of the inverse of a coercive kernel
with exponential decay. -/
def PoleStiffness.Stmt : Prop :=
  ∀ d : ℕ, ∀ c B a : ℝ, 0 < c → 0 < B → 0 < a → ∀ L : ℕ, 10 ≤ L →
  ∃ Λ : ℝ, 0 < Λ ∧
  ∀ g : Grid, g.L = L → g.Legal → ∀ D : ConditionalData g d, D.Precision c B a →
    D.stiffness.PosDef ∧ D.stiffness⁻¹ = D.covariance ∧ ∀ i, ∑ k, |D.covariance i k| ≤ Λ

/-- P2:L2714–2716. The scaled potentials form a family near the pole, and the coordinates of the
scaled law have moments bounded before the centre constants and the radii: the minimum is at zero
by reflection, and the convexity constant precedes the side. The exponent is arbitrary, so the
same statement gives the tail which absorbs the derivatives of the cutoff. Sources:
`RegularFamily`, `ConditionalConvexity`, `EuclidRadiusExponential`. The fixed profiles of the
penalty and of the wall in these sources do not enter here. -/
def ScaledLaw.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ p₁ : ℝ≥0, 2 ≤ p₁ → ∃ Λ : ℝ, 0 < Λ ∧
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) → ∀ M' p : ℝ, 0 < M' → 0 < p →
  ∀ Cc ac : ℝ, 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
    D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    (∃ (U : Set (g.Y × Fin d → ℝ)) (γ : ℝ), EuclidFamily U D.scaledW γ ∧ 0 ∈ U) ∧
    ∀ i, MemLp (fun y => y i) (p₁ : ℝ≥0∞) (euclidLaw 1 (D.scaledW 0)) ∧
      euclidLp (euclidLaw 1 (D.scaledW 0)) p₁ (fun y => y i) ≤ Λ

/-- P2:L2714–2716. The remainder of the expansion, for any polynomials which represent the two
terms. Taylor's formula at order eight for the part without the area terms and at order six for
the logarithms; the terms of odd degree vanish. The derivatives of the cutoff along the segment
occur only where a coordinate is of order τ√b, which high moments absorb. Sources: `PoleCoreJets`,
`PolePolynomials`, `ScaledLaw`, `RegularChartIdentity`. -/
def ScaledRemainder.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) → ∀ M' p : ℝ, 0 < M' → 0 < p →
  ∀ p₁ : ℝ≥0, 2 ≤ p₁ → ∃ Λ : ℝ, 0 < Λ ∧
  ∀ Cc ac : ℝ, 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
    D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ P₂ P₄ : MvPolynomial ((g.Y × Fin d) ⊕ EuclidCoord g.X d) ℝ,
      (∀ θ y, D.actionTerms (coordField θ) y =
        (MvPolynomial.eval (Sum.elim θ y) P₂, MvPolynomial.eval (Sum.elim θ y) P₄)) →
      let t := D.b⁻¹
      let μ := euclidLaw 1 (D.scaledW 0)
      let err := fun θ y => D.scaledW θ y - ((∑ i, ∑ k, y i * D.stiffness i k * y k)/2 +
        (∑ i, ∑ k, θ i * D.schurMatrix i k * θ k)/2 +
        t * MvPolynomial.eval (Sum.elim θ y) P₂ + t^2 * MvPolynomial.eval (Sum.elim θ y) P₄)
      ∀ (J : List (g.Y × Fin d)) (C : List (EuclidCoord g.X d)),
        (J = [] ∧ C.length = 1) ∨ (C = [] ∧ 1 ≤ J.length ∧ J.length ≤ 6) →
        MemLp (euclidJet err J C 0) (p₁ : ℝ≥0∞) μ ∧
        euclidLp μ p₁ (euclidJet err J C 0) ≤ Λ * t^3

end
end SigmaModel
