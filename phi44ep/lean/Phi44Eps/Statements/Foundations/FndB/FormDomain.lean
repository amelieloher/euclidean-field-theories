module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
public import Phi44Eps.Defs.S9.Chain
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# The form domain of a finite system, and the inequality of Brascamp and Lieb

Background for the dynamics (paper `paper/phi44eps.tex`, lines 5814–5846, 5867, 6144, 6163–6176, 6207–6226, 6341, 6507–6512, 6600–6604, 7640, 7928; survey rows B9, B10).

The form domain of a law `μ` (line 5814) is `InFormDomain μ f V` of P1b: `(f, V)` is a limit in `L²` of the pairs `(F, ∂F)`, `F` smooth with compact support. It does not depend on the mobility `Bᵀ B` as
long as `B` is invertible. The gradient of `f ∈ L²` is a class `V` of functions with values in `EuclideanSpace ℝ X`; `gradientEnergy B μ V = ∫ |B V|² dμ`.

All statements are for a law with a density `e^{-U}`, `U` of class `C²`; no growth of `U` is assumed where none is written.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Matrix InnerProductSpace

namespace Phi44Eps

section Defs

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- `|v|² = ∑ₓ v(x)²`. -/
def normSq (v : X → ℝ) : ℝ := ∑ x, v x ^ 2

omit [DecidableEq X] in
/-- The energy `∫ |B V|² dμ` of a gradient `V` in the form domain; for `V = ∂F` it is `dirichletEnergy B μ F`. -/
def gradientEnergy (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) (V : Lp (EuclideanSpace ℝ X) 2 μ) : ℝ := ∫ φ, normSq (B *ᵥ (V φ).ofLp) ∂μ

end Defs

/-! ### The form domain -/

/-- **Functions in the form domain** (background; line 5814). "It contains the locally Lipschitz functions which grow, with their gradients, at most polynomially." Here for every locally Lipschitz function which is
in `L²` with its gradient; this contains the paper's case, where the law has moments of all orders, and the forms of Sections 15 and 16. The gradient in the form domain is the gradient that exists almost everywhere. -/
def LipschitzInFormDomain.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (U : (X → ℝ) → ℝ), ContDiff ℝ 2 U → IsProbabilityMeasure (gibbsMeasure U) →
    ∀ F : (X → ℝ) → ℝ, LocallyLipschitz F → ∀ (hF : MemLp F 2 (gibbsMeasure U)),
      MemLp (fun φ => (WithLp.toLp 2 (spinGradient F φ) : EuclideanSpace ℝ X)) 2 (gibbsMeasure U) → ∃ V : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U),
        InFormDomain (gibbsMeasure U) (hF.toLp F) V ∧ ∀ᵐ φ ∂gibbsMeasure U, (V φ).ofLp = spinGradient F φ

/-- **Rules for the form domain** (background; lines 6144, 6163, 6341, 7640).
* The gradient is determined by the function (this clause is in `DiffusionSemigroupProperties.Stmt`), and "only constants have the energy zero".
* The product with a bounded, locally Lipschitz function `χ` whose gradient is bounded stays in the form domain, and `∂(χ f) = χ ∂f + f ∂χ`.
* An increasing function has a nonnegative gradient. -/
def FormDomainRules.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (U : (X → ℝ) → ℝ), ContDiff ℝ 2 U → IsProbabilityMeasure (gibbsMeasure U) →
    ∀ (f : Lp ℝ 2 (gibbsMeasure U)) (V : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)), InFormDomain (gibbsMeasure U) f V →
      (V = 0 → ∃ c : ℝ, ∀ᵐ φ ∂gibbsMeasure U, f φ = c) ∧
      (∀ (χ : (X → ℝ) → ℝ) (C : ℝ), LocallyLipschitz χ → (∀ φ, |χ φ| ≤ C) → (∀ᵐ φ : X → ℝ, ‖fderiv ℝ χ φ‖ ≤ C) →
        ∃ (f' : Lp ℝ 2 (gibbsMeasure U)) (V' : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)), InFormDomain (gibbsMeasure U) f' V' ∧
          (∀ᵐ φ ∂gibbsMeasure U, f' φ = χ φ * f φ) ∧ ∀ᵐ φ ∂gibbsMeasure U, ∀ x, (V' φ).ofLp x = χ φ * (V φ).ofLp x + f φ * spinGradient χ φ x) ∧
      ∀ g : (X → ℝ) → ℝ, Monotone g → f =ᵐ[gibbsMeasure U] g → ∀ᵐ φ ∂gibbsMeasure U, ∀ x, 0 ≤ (V φ).ofLp x

/-- **The form domain under a change of the law** (background; line 6205, where `F` in the form domain for `(R,h)` is in that for `(ρ,h_ρ)` for almost every `h_ρ`, and line 6341, where `f q` is used with a density `q`).
If the density `e^{U-U'}` of `μ'` with respect to `μ` is bounded, the form domain of `μ` is contained in that of `μ'`, with the same gradient. If it is bounded with its gradient in the sense of the second hypothesis, the product of
`f` in the form domain of `μ'` and the density is in the form domain of `μ`, with the gradient given by the product rule. -/
def FormDomainChangeOfLaw.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (U U' : (X → ℝ) → ℝ) (C : ℝ), ContDiff ℝ 2 U → ContDiff ℝ 2 U' → IsProbabilityMeasure (gibbsMeasure U) → IsProbabilityMeasure (gibbsMeasure U') →
    (∀ φ, Real.exp (U φ - U' φ) ≤ C) →
      (∀ (f : Lp ℝ 2 (gibbsMeasure U)) (V : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)), InFormDomain (gibbsMeasure U) f V →
        ∃ (f' : Lp ℝ 2 (gibbsMeasure U')) (V' : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U')), InFormDomain (gibbsMeasure U') f' V' ∧ f' =ᵐ[gibbsMeasure U'] f ∧ V' =ᵐ[gibbsMeasure U'] V) ∧
      ((∀ φ, Real.exp (U φ - U' φ) * normSq (spinGradient U φ - spinGradient U' φ) ≤ C) →
        ∀ (f : Lp ℝ 2 (gibbsMeasure U')) (V : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U')), InFormDomain (gibbsMeasure U') f V →
          ∃ (f' : Lp ℝ 2 (gibbsMeasure U)) (V' : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)), InFormDomain (gibbsMeasure U) f' V' ∧
            (∀ᵐ φ ∂gibbsMeasure U, f' φ = Real.exp (U φ - U' φ) * f φ) ∧
            ∀ᵐ φ ∂gibbsMeasure U, (V' φ).ofLp = Real.exp (U φ - U' φ) • ((V φ).ofLp + f φ • (spinGradient U φ - spinGradient U' φ)))

/-- **The equation of the resolvent** (background; lines 5832–5836, e.obs.pair and e.obs.var, 6163–6171). Let `F_* = κ(κ - 𝓛)⁻¹ f`. It lies in the form domain, with a gradient `V_*`, and for every `F` in the form
domain, with the gradient `V`,
`∫ ⟨B V_*, B V⟩ dμ = κ ∫ (f - F_*) F dμ`, and
`∫ (f - F)² + κ⁻¹ ∫ |B V|² = Γ_κ + ∫ (F - F_*)² + κ⁻¹ ∫ |B (V - V_*)|²`.
So the infimum `Γ_κ = diffusionResponse B μ κ f` is the minimum over the form domain, attained only at `F_*`; `F_*` has the mean of `f`. -/
def ResolventEquation.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ), IsUnit B.det → ContDiff ℝ 2 U → IsProbabilityMeasure (gibbsMeasure U) →
    ∀ (f : Lp ℝ 2 (gibbsMeasure U)) (κ : ℝ), 0 < κ → ∃ Vs : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U),
      InFormDomain (gibbsMeasure U) (diffusionResolvent B (gibbsMeasure U) κ f) Vs ∧
      ∫ φ, diffusionResolvent B (gibbsMeasure U) κ f φ ∂gibbsMeasure U = ∫ φ, f φ ∂gibbsMeasure U ∧
      ∀ (F : Lp ℝ 2 (gibbsMeasure U)) (V : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)), InFormDomain (gibbsMeasure U) F V →
        ∫ φ, (B *ᵥ (Vs φ).ofLp) ⬝ᵥ (B *ᵥ (V φ).ofLp) ∂gibbsMeasure U = κ * ⟪f - diffusionResolvent B (gibbsMeasure U) κ f, F⟫_ℝ ∧
        ‖f - F‖ ^ 2 + κ⁻¹ * gradientEnergy B (gibbsMeasure U) V =
          diffusionResponse B (gibbsMeasure U) κ f + ‖F - diffusionResolvent B (gibbsMeasure U) κ f‖ ^ 2 + κ⁻¹ * gradientEnergy B (gibbsMeasure U) (V - Vs)

/-- **The semigroup and the resolvent are contractions of every `L^m`** (background; e.obs.moments, line 6195), and they preserve positivity. The norms are Mathlib's `eLpNorm`, in `[0,∞]`; `f ∈ L²`. The second bound in
e.obs.moments follows by the triangle inequality. -/
def SemigroupContraction.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ), IsUnit B.det → ContDiff ℝ 2 U → IsProbabilityMeasure (gibbsMeasure U) →
    ∀ (f : Lp ℝ 2 (gibbsMeasure U)),
      (∀ m : ℝ≥0∞, 1 ≤ m → (∀ t : ℝ, 0 ≤ t → eLpNorm (diffusionSemigroup B (gibbsMeasure U) t f) m (gibbsMeasure U) ≤ eLpNorm f m (gibbsMeasure U)) ∧
        ∀ κ : ℝ, 0 < κ → eLpNorm (diffusionResolvent B (gibbsMeasure U) κ f) m (gibbsMeasure U) ≤ eLpNorm f m (gibbsMeasure U)) ∧
      ((∀ᵐ φ ∂gibbsMeasure U, 0 ≤ f φ) → (∀ t : ℝ, 0 ≤ t → ∀ᵐ φ ∂gibbsMeasure U, 0 ≤ diffusionSemigroup B (gibbsMeasure U) t f φ) ∧
        ∀ κ : ℝ, 0 < κ → ∀ᵐ φ ∂gibbsMeasure U, 0 ≤ diffusionResolvent B (gibbsMeasure U) κ f φ)

/-- **The gradient of the resolvent is an average of the gradients of the semigroup** (background; line 6604: "We average over `t` with the density `κe^{-κt}`"), in the form in which it is used. If the gradient of
`e^{t𝓛} f` has an `L^m` norm of at most `N(t)` for almost every `t > 0`, and `κe^{-κt} N(t)` is integrable, then the gradient of `κ(κ - 𝓛)⁻¹ f` has an `L^m` norm of at most `∫₀^∞ κe^{-κt} N(t) dt`. The gradients are
measured by `|B V|`, and `1 ≤ m < ∞`. -/
def ResolventGradientBound.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ), IsUnit B.det → ContDiff ℝ 2 U → IsProbabilityMeasure (gibbsMeasure U) →
    ∀ (f : Lp ℝ 2 (gibbsMeasure U)) (κ : ℝ) (m : ℝ≥0∞) (N : ℝ → ℝ), 0 < κ → 1 ≤ m → m < ⊤ → (∀ t, 0 ≤ N t) → IntegrableOn (fun t => κ * Real.exp (-κ * t) * N t) (Ioi 0) →
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∃ V : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U), InFormDomain (gibbsMeasure U) (diffusionSemigroup B (gibbsMeasure U) t f) V ∧
        eLpNorm (fun φ => √(normSq (B *ᵥ (V φ).ofLp))) m (gibbsMeasure U) ≤ ENNReal.ofReal (N t)) →
      ∀ V : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U), InFormDomain (gibbsMeasure U) (diffusionResolvent B (gibbsMeasure U) κ f) V →
        eLpNorm (fun φ => √(normSq (B *ᵥ (V φ).ofLp))) m (gibbsMeasure U) ≤ ENNReal.ofReal (∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * N t)

/-- **Conditional means with a Gaussian noise preserve the form domain** (background; lines 7928 and 8660–8690: "Since `η = D_{s₀}φ + ζ_{s₀}` …, we have `∂F = Σ_∞ E[∇U | φ]`"). Let `φ` have the law `e^{-U}`, let `ζ` be an
independent centred Gaussian field with the covariance `S`, and let the law of `η = h + A φ + ζ` be `e^{-U'}`. If `u` is in the form domain of the law of `η`, with the gradient `V`, then `F(φ) = E[u(η) | φ]` is in the
form domain of the law of `φ`, and `∂F(φ) = Aᵀ E[V(η) | φ]`. -/
def FormDomainTransition.Stmt : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (U : (X → ℝ) → ℝ) (U' : (Y → ℝ) → ℝ) (A : Matrix Y X ℝ) (S : Matrix Y Y ℝ) (h : Y → ℝ),
    ContDiff ℝ 2 U → ContDiff ℝ 2 U' → IsProbabilityMeasure (gibbsMeasure U) → S.PosSemidef →
    ((gibbsMeasure U).prod (centredGaussian S)).map (fun p => h + A *ᵥ p.1 + p.2) = gibbsMeasure U' →
    ∀ (u : Lp ℝ 2 (gibbsMeasure U')) (V : Lp (EuclideanSpace ℝ Y) 2 (gibbsMeasure U')), InFormDomain (gibbsMeasure U') u V →
      ∃ (F : Lp ℝ 2 (gibbsMeasure U)) (V' : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)), InFormDomain (gibbsMeasure U) F V' ∧
        (∀ᵐ φ ∂gibbsMeasure U, F φ = ∫ z, u (h + A *ᵥ φ + z) ∂centredGaussian S) ∧
        ∀ᵐ φ ∂gibbsMeasure U, (V' φ).ofLp = Aᵀ *ᵥ fun y => ∫ z, (V (h + A *ᵥ φ + z)).ofLp y ∂centredGaussian S

/-! ### The inequality of Brascamp and Lieb -/

/-- **Brascamp and Lieb** [BrLi, Theorem 4.1] (cited background; lines 5867 and 6507–6510). If `∂²U ≥ M` with a positive definite matrix `M`, then the law `e^{-U}` has all exponential moments, and
`var(F) ≤ ∫ ⟨∂F, M⁻¹ ∂F⟩` for every `F` in the form domain. The paper uses it with `M = 1` (line 5867) and with `M = (1/10)(θΣ)⁻¹` (line 6507). -/
def BrascampLieb.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (U : (X → ℝ) → ℝ) (M : Matrix X X ℝ), M.PosDef → ContDiff ℝ 2 U → HessianBoundedBelow M U → IsProbabilityMeasure (gibbsMeasure U) →
    (∀ a : ℝ, Integrable (fun φ : X → ℝ => Real.exp (a * ‖φ‖)) (gibbsMeasure U)) ∧
    ∀ (F : Lp ℝ 2 (gibbsMeasure U)) (V : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)), InFormDomain (gibbsMeasure U) F V →
      Var[F; gibbsMeasure U] ≤ ∫ φ, (V φ).ofLp ⬝ᵥ (M⁻¹ *ᵥ (V φ).ofLp) ∂gibbsMeasure U

/-! ### Checks -/

/-- A test function is in the form domain, and its gradient there is the usual one. -/
theorem inFormDomain_of_testFunction {X : Type*} [Fintype X] [DecidableEq X] {μ : Measure (X → ℝ)} (F : SpinTestFunction X) {f : Lp ℝ 2 μ} {V : Lp (EuclideanSpace ℝ X) 2 μ} (hf : f =ᵐ[μ] F.1)
    (hV : ∀ᵐ φ ∂μ, (V φ).ofLp = spinGradient F.1 φ) : InFormDomain μ f V := by
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨F, hf, ?_⟩)
  filter_upwards [hV] with φ h
  simp [← h]

/-- A function of class `C¹` which grows, with its gradient, at most polynomially is locally Lipschitz. -/
theorem IsPolyC1.locallyLipschitz {X : Type*} [Fintype X] [DecidableEq X] {F : (X → ℝ) → ℝ} (h : IsPolyC1 F) : LocallyLipschitz F :=
  h.contDiff.locallyLipschitz

end Phi44Eps
