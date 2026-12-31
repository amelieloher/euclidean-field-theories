module

public import SigmaModel.Defs.Stiff.Expansion
public import SigmaModel.Statements.Stiff.Regular

/-!
# p.grad.regular, Step 4, P2:L2707–2737
Expansion of a free energy near a Gaussian with constants independent of the volume. The two
first statements are abstract. The degrees of the two polynomials are those of S₂ and S₄, and the
powers of t = 1/b are explicit.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped ContDiff Matrix ENNReal NNReal

namespace SigmaModel

noncomputable section

/-- P2:L2717–2727. Moments of polynomials under a law which satisfies the integration by parts
of exp(-S₀ - t S₂ - t² S₄) up to an error r. Iterate y_a = Σ_j A⁻¹_aj (Ay)_j: a degree is lost, or
a power of t is gained. The Gaussian expression satisfies the same recursion modulo t³. The
polynomials enter by the sums of their coefficients only, so the volume does not occur. -/
def GaussianMoments.Stmt : Prop :=
  ∀ k : ℕ, ∃ p : ℝ≥0, 2 ≤ p ∧ ∀ Λ : ℝ, 0 < Λ → ∃ C : ℝ, 0 < C ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Measure (ι → ℝ)), IsProbabilityMeasure μ →
  ∀ (A : Matrix ι ι ℝ) (S₂ S₄ : MvPolynomial ι ℝ) (r : ι → (ι → ℝ) → ℝ) (t : ℝ),
    A.PosDef → (∀ i, ∑ j, |A⁻¹ i j| ≤ Λ) → 0 ≤ t → t ≤ 1 →
    S₂.totalDegree ≤ 4 → S₄.totalDegree ≤ 6 →
    (∀ i, coefficientSum (MvPolynomial.pderiv i S₂) ≤ Λ ∧
      coefficientSum (MvPolynomial.pderiv i S₄) ≤ Λ) →
    (∀ i, MemLp (fun y => y i) (p : ℝ≥0∞) μ ∧ euclidLp μ p (fun y => y i) ≤ Λ) →
    (∀ i, MemLp (r i) (p : ℝ≥0∞) μ ∧ euclidLp μ p (r i) ≤ Λ * t^3) →
    (∀ i (F : MvPolynomial ι ℝ),
      ∫ y, (A *ᵥ y) i * MvPolynomial.eval y F ∂μ =
        ∫ y, (MvPolynomial.eval y (MvPolynomial.pderiv i F) - MvPolynomial.eval y F *
          (t * MvPolynomial.eval y (MvPolynomial.pderiv i S₂) +
            t^2 * MvPolynomial.eval y (MvPolynomial.pderiv i S₄) + r i y)) ∂μ) →
    ∀ F : MvPolynomial ι ℝ, F.totalDegree ≤ k → coefficientSum F ≤ Λ →
      let γ := Bg.gaussianCoords 0 A⁻¹
      let f := fun y => MvPolynomial.eval y F - ∫ z, MvPolynomial.eval z F ∂γ
      let s₂ := fun y => MvPolynomial.eval y S₂ - ∫ z, MvPolynomial.eval z S₂ ∂γ
      |(∫ y, MvPolynomial.eval y F ∂μ) - ((∫ y, MvPolynomial.eval y F ∂γ) -
        t * (∫ y, f y * s₂ y ∂γ) +
        t^2 * ((∫ y, f y * s₂ y ^ 2 ∂γ) / 2 - ∫ y, f y * MvPolynomial.eval y S₄ ∂γ))| ≤ C * t^3

/-- P2:L2714–2735. The derivatives at parameter zero of the free energy at strength one. By
`EuclidLogCumulants` only cumulants of at most two groups matter modulo t³, because S₀ has no
mixed term; the two groups give the derivative of the variance. The derivatives of the
polynomials and of the error are needed in one coordinate, or in one to six parameters. -/
def GaussianFreeEnergy.Stmt : Prop :=
  ∀ d : ℕ, ∃ p : ℝ≥0, 2 ≤ p ∧ ∀ Λ : ℝ, 0 < Λ → ∃ C : ℝ, 0 < C ∧
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U : Set (κ → ℝ)) (W : (κ → ℝ) → EuclidCoords ι d → ℝ) (γ : ℝ)
    (A : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ) (S : Matrix κ κ ℝ)
    (P₂ P₄ : MvPolynomial (κ ⊕ EuclidCoord ι d) ℝ) (t : ℝ),
    EuclidFamily U W γ → 0 ∈ U →
    A.PosDef → (∀ i, ∑ j, |A⁻¹ i j| ≤ Λ) → 0 ≤ t → t ≤ 1 →
    P₂.totalDegree ≤ 4 → P₄.totalDegree ≤ 6 →
    let μ := euclidLaw 1 (W 0)
    let err := fun θ y => W θ y - ((∑ a, ∑ c, y a * A a c * y c)/2 +
      (∑ k, ∑ l, θ k * S k l * θ l)/2 +
      t * MvPolynomial.eval (Sum.elim θ y) P₂ + t^2 * MvPolynomial.eval (Sum.elim θ y) P₄)
    (∀ c, MemLp (fun y => y c) (p : ℝ≥0∞) μ ∧ euclidLp μ p (fun y => y c) ≤ Λ) →
    (∀ (J : List κ) (C : List (EuclidCoord ι d)),
      (J = [] ∧ C.length = 1) ∨ (C = [] ∧ 1 ≤ J.length ∧ J.length ≤ 6) →
      coefficientSum (polynomialJet P₂ J C) ≤ Λ ∧ coefficientSum (polynomialJet P₄ J C) ≤ Λ ∧
      MemLp (euclidJet err J C 0) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (euclidJet err J C 0) ≤ Λ * t^3) →
    ∀ m : ℕ, 1 ≤ m → m ≤ 6 → ∀ label : Fin m → κ,
      |euclidParamPartial (fun θ => euclidFreeEnergy 1 (W θ)) (List.ofFn label) 0 -
        euclidParamPartial (fun θ =>
          let G := gaussianTerms A⁻¹ (fun y => (MvPolynomial.eval (Sum.elim θ y) P₂,
            MvPolynomial.eval (Sum.elim θ y) P₄))
          (∑ k, ∑ l, θ k * S k l * θ l)/2 + t * G.1 + t^2 * G.2) (List.ofFn label) 0| ≤
        C * t^3

/-- P2:L2708–2716. The hypotheses of `GaussianFreeEnergy` for the scaled potential. The
exponents p are arbitrary; the bound Λ is fixed before the centre constants and the radii, since
the derivatives of the truncation occur only where a coordinate has size of order τ, which the
tail absorbs. Sources: `RegularFamily`, `ConditionalInverse`, `RegularChartIdentity`. -/
def RegularScaledTaylor.Stmt : Prop :=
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
    D.stiffness.PosDef ∧ D.stiffness⁻¹ = D.covariance ∧
    (∀ i, ∑ k, |D.covariance i k| ≤ Λ) ∧
    ∃ (U : Set (g.Y × Fin d → ℝ)) (γ : ℝ)
      (P₂ P₄ : MvPolynomial ((g.Y × Fin d) ⊕ EuclidCoord g.X d) ℝ),
      EuclidFamily U D.scaledW γ ∧ 0 ∈ U ∧ P₂.totalDegree ≤ 4 ∧ P₄.totalDegree ≤ 6 ∧
      (∀ θ y, D.actionTerms (coordField θ) y =
        (MvPolynomial.eval (Sum.elim θ y) P₂, MvPolynomial.eval (Sum.elim θ y) P₄)) ∧
      let t := D.b⁻¹
      let μ := euclidLaw 1 (D.scaledW 0)
      let err := fun θ y => D.scaledW θ y - ((∑ i, ∑ k, y i * D.stiffness i k * y k)/2 +
        (∑ i, ∑ k, θ i * D.schurMatrix i k * θ k)/2 +
        t * MvPolynomial.eval (Sum.elim θ y) P₂ + t^2 * MvPolynomial.eval (Sum.elim θ y) P₄)
      (∀ i, MemLp (fun y => y i) (p₁ : ℝ≥0∞) μ ∧ euclidLp μ p₁ (fun y => y i) ≤ Λ) ∧
      ∀ (J : List (g.Y × Fin d)) (C : List (EuclidCoord g.X d)),
        (J = [] ∧ C.length = 1) ∨ (C = [] ∧ 1 ≤ J.length ∧ J.length ≤ 6) →
        coefficientSum (polynomialJet P₂ J C) ≤ Λ ∧ coefficientSum (polynomialJet P₄ J C) ≤ Λ ∧
        MemLp (euclidJet err J C 0) (p₁ : ℝ≥0∞) μ ∧
        euclidLp μ p₁ (euclidJet err J C 0) ≤ Λ * t^3

/-- P2:L2709–2713, L2728–2735. The formal change from the moving frames at the prediction to the
fixed pole chart, u = Pv + y'. No constants and no estimate. The identity includes the terms
without v, since both sides are the expansion of the same integral with the same product area.
The quadratic part has no mixed term because A P = Qᵀ, and the odd parts vanish by reflection.
The side is at least 10 as everywhere in the paper: the rows of Q have sum one only if a block has
sites in the support of the bump, which fails for L = 2. -/
def RegularChartIdentity.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ g : Grid, ∀ D : ConditionalData g d,
  ∀ (c B a csp M' p Cc ac Ch ch vh : ℝ) (M Ader : ℕ → ℝ) (j : ℕ), 0 < c →
    10 ≤ g.L →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    (∀ v z, D.coreTerm 2 v z =
      (∑ x, ∑ y, g.A D.φ D.incoming.K x y * inner ℝ (euclidSite z x) (euclidSite z y))/2 +
        (∑ Y, ∑ Z, GridSchur g D.φ D.incoming.K Y Z * inner ℝ (v Y) (v Z))/2) ∧
    (∀ v z, D.coreTerm 1 v z = 0 ∧ D.coreTerm 3 v z = 0 ∧ D.coreTerm 5 v z = 0) ∧
    ∀ v, gaussianTerms D.covariance (D.actionTerms v) =
      driftGaussianTerms (g.Q D.φ) D.tensors (g.C D.φ D.incoming.K) v

/-- P2:L2735–2736. Decay of the coefficients of the finite map on an actual grid. The Gaussian
covariance keeps only pairings which join its two factors. The rate precedes the side. -/
def RegularMapDecay.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a : ℝ, 0 < c → 0 < B → 0 < a →
  ∃ rate : ℝ, 0 < rate ∧
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) → ∃ C : ℝ, 0 < C ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d, D.φ = φ →
  ∀ (M' p Cc ac Ch ch vh : ℝ) (Ader : ℕ → ℝ) (j : ℕ),
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    (∀ Y Z, |GridSchur g φ D.incoming.K Y Z| ≤ C * Real.exp (-rate * siteDist Y Z)) ∧
    ∀ m : ℕ, m = 2 ∨ m = 4 ∨ m = 6 →
    ∀ (I : Fin m → g.Y) (v : Fin m → Amb d), (∀ i, ‖v i‖ ≤ 1) →
      |(driftFiniteCorrections (g.Q φ) D.tensors m).1 I v| +
        |(driftFiniteCorrections (g.Q φ) D.tensors m).2 I v| ≤
          C * Real.exp (-rate * diameter I)

/-- P2:L2596–2601 with the proof L2735–2737. `GaussianFreeEnergy` for the scaled potential gives
the power b^(-(8-m)/2) at a pole; `RegularFreeEnergy` and the derivatives of the pole chart carry
it to the output. The decay of both terms (`EuclidLogTree` with `RegularDerivatives`,
`RegularMapDecay`) is used with a weight below 1/12, instead of 1/12 in the text, because its
constant depends on the tests and is absorbed by b₀. The constant CL precedes the centre constants
and the tests. -/
def RegularJetEstimate.Stmt : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ φ, IsBump φ → ∀ c B a vh : ℝ,
    0 < c → 0 < B → 0 < a → 0 < vh →
  ∀ (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2)),
  ∃ rate₀ : ℝ, 0 < rate₀ ∧
  ∀ rate : ℝ, 0 < rate → rate ≤ rate₀ →
  ∀ csp : ℝ, 0 < csp → ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, 8 ≤ L*csp →
  ∀ M : ℕ → ℝ, (∀ m, 0 < M m) → ∀ M' p : ℝ, 0 < M' → 0 < p →
  ∃ CL : ℝ, 0 < CL ∧
  ∀ Cc ac : ℝ, 0 < Cc → 0 < ac →
  ∃ τ₀ σ₀ : ℝ, 0 < τ₀ ∧ τ₀ < 1 ∧ 0 < σ₀ ∧ σ₀ < 1/100 ∧
  ∀ tests : Tests, tests.Valid → ConditionalRadii tests τ₀ σ₀ →
  ∀ (penCut : PassProfile (2*tests.σ^2) (4*tests.σ^2)) (wallCut : PassProfile 1 2),
  ∀ j Ader Ch ch, 0 < Ch → 0 < ch →
  ∃ b₀ : ℝ, 1 ≤ b₀ ∧
  ∀ g : Grid, g.L = L → ∀ D : ConditionalData g d,
    D.φ = φ → D.tests = tests → D.trunc = trunc → D.radial = radial →
    HEq D.penCut penCut → D.wallCut = wallCut → b₀ ≤ D.b →
    D.Input c B a csp M' p Cc ac Ch ch vh M Ader j →
    ∀ θ : ℝ, 1/2 ≤ θ → θ ≤ 2 → ∀ K' : Matrix g.Y g.Y ℝ, IsScalarHessian (D.output θ) K' →
      RegularJetErrors D θ CL rate K'

end
end SigmaModel
