module

public import Phi44Eps.Statements.S15.GoodStatements
public import Phi44Eps.Defs.S15.Response
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Moments.Variance

/-!
# Variational formulas and the Poincaré inequality: Lemmas 15.8 and 15.9 (paper, lines 5811–5888)

All statements are exact, for every real mass on every torus. `0 < g < ∞` where the gradient enters; `VarianceAlongScales.Stmt` is for `0 < g ≤ ∞`, as Appendix A uses it (line 9449).

**The form domain.** `InFormDomain μ f V` of P1b: `f ∈ L²(μ)` is in the closure of the smooth functions with compact support, and `V` is its gradient. `torusSpinResponse` is the infimum of the energy over the smooth functions
with compact support; `VariationalFormulas.partMinimum.Stmt` says that it is the minimum over the form domain, and that it is `Γ_κ[v]` for every stationary dynamics.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology Matrix

namespace Phi44Eps

/-! ### Lemma 15.8 -/

/-- **Lemma 15.8, Variational formulas** (`l.vol.variational`, line 5816), the minimum (e.vol.min). Paper: "Let `κ > 0` and `v : 𝕋_n → ℝ`. Over all `F` in the form domain of `𝔼`,
`Γ_κ[v] = min_F (𝔼[(X_v - F)²] + κ⁻¹ 𝔼[|∂F|²])`."

Form. The left side is `responseForm φ P κ v` for every stationary dynamics `φ`; the infimum over the smooth functions with compact support is `torusSpinResponse`. The minimum over the form domain has the same value and is attained. -/
def VariationalFormulas.partMinimum.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → g < ⊤ → ∀ (lam : ℝ) (n : ℕ) [NeZero n] (κ : ℝ) (v : TorusField n), 0 < κ →
    let μ := torusLaw n ε g lam 0 0
    let E : Lp ℝ 2 μ → Lp (EuclideanSpace ℝ (TorusSite n)) 2 μ → ℝ := fun F V => ∫ φ, (fieldPairing v φ - F φ) ^ 2 ∂μ + κ⁻¹ * ∫ φ, ‖V φ‖ ^ 2 ∂μ
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : TorusSite n → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → TorusField n),
      IsTorusDynamics ε g lam n W φ P → responseForm φ P κ v = torusSpinResponse ε g lam n κ v) ∧
    (∀ F V, InFormDomain μ F V → torusSpinResponse ε g lam n κ v ≤ E F V) ∧
    ∃ F V, InFormDomain μ F V ∧ torusSpinResponse ε g lam n κ v = E F V

/-- **Lemma 15.8, Variational formulas** (`l.vol.variational`, line 5816), the lower bound (e.vol.lower). Paper: "Let `r > 0` and `V ≔ 𝔼[var(X_v | h_r)] > 0`, and let `S ≥ 0` be such that
`(𝔼[cov(X_v,F | h_r)])² ≤ S 𝔼[|∂F|²]` for all these `F`. Then `Γ_κ[v] ≥ V²/(V + κS)`."

Form. The hypothesis is required only for smooth `F` with compact support. This is a weaker hypothesis than that of the paper, so the statement is stronger; the density argument at lines 7959 and 8588 is not needed. `𝔼[cov(·,· | h_r)]` is
`meanCondCov` for the base `(∞,0)`. -/
def VariationalFormulas.partLower.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → g < ⊤ → ∀ (lam : ℝ) (n : ℕ) [NeZero n] (κ r S : ℝ) (v : TorusField n), 0 < κ → 0 < r → 0 ≤ S →
    let V := meanCondCov n ε g lam r ⊤ 0 (fieldPairing v) (fieldPairing v)
    0 < V → (∀ F : SpinTestFunction (TorusSite n), meanCondCov n ε g lam r ⊤ 0 (fieldPairing v) F.1 ^ 2 ≤ S * dirichletEnergy 1 (torusLaw n ε g lam 0 0) F.1) →
      V ^ 2 / (V + κ * S) ≤ torusSpinResponse ε g lam n κ v

/-- **The upper bound for the mobility** (e.vol.upper, unnumbered fact, line 5844). Paper: "For `v = v₀` and `F = X_{v₀} + f` the first formula bounds the mobility: `1/a(κ) ≤ 𝔼[|v₀ + ∂f|²] + κ𝔼[f²]` for every `f` in the form domain."

Form. On the torus `1/a(κ) = κΓ_κ[v₀]` (line 5804). `V` is the gradient of `f`. -/
def VariationalFormulas.partMobility.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → g < ⊤ → ∀ (lam : ℝ) (n : ℕ) [NeZero n] (κ : ℝ), 0 < κ →
    let μ := torusLaw n ε g lam 0 0
    ∀ f V, InFormDomain μ f V →
      κ * torusSpinResponse ε g lam n κ (zeroWave n) ≤ ∫ φ, ‖WithLp.toLp 2 (zeroWave n) + V φ‖ ^ 2 ∂μ + κ * ∫ φ, f φ ^ 2 ∂μ

/-- **The conditional variance is positive** (unnumbered fact, line 5911): "then `V > 0`, since the field has a density". For `0 < g < ∞`, every `r > 0`, every base and every `v ≠ 0`. -/
def ConditionalVariancePositive.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → g < ⊤ → ∀ (lam : ℝ) (n : ℕ) [NeZero n] (R : ℝ≥0∞) (h : TorusField n), IsChainBase R h →
    ∀ r ∈ chainLengths R, ∀ v : TorusField n, v ≠ 0 → 0 < meanCondCov n ε g lam r R h (fieldPairing v) (fieldPairing v)

/-- **Functions in the form domain** (background, line 5814). Paper: "It contains the locally Lipschitz functions which grow, with their gradients, at most polynomially." For `0 < g < ∞` and the law of any finite system with any matrix `J` and
source `h`. A locally Lipschitz function is differentiable almost everywhere (Rademacher), and its gradient there is `spinGradient F`; the law has a density, so the null set does not matter. -/
def LocallyLipschitzInFormDomain.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ), 0 < g → g < ⊤ →
    ∀ (F : (X → ℝ) → ℝ) (C : ℝ) (k : ℕ), LocallyLipschitz F → (∀ φ, |F φ| ≤ C * (1 + ‖φ‖) ^ k) → (∀ φ, DifferentiableAt ℝ F φ → ‖spinGradient F φ‖ ≤ C * (1 + ‖φ‖) ^ k) →
      let μ := ferroLaw g b J h
      ∃ (hF : MemLp F 2 μ) (hV : MemLp (fun φ => (WithLp.toLp 2 (spinGradient F φ) : EuclideanSpace ℝ X)) 2 μ), InFormDomain μ (hF.toLp F) (hV.toLp _)

/-! ### Lemma 15.9 -/

/-- **Lemma 15.9, Poincaré inequality at an arbitrary source** (`l.vol.poincare`, line 5851). Paper: "Let `λ` be the mass on `𝕋_n`, and let `s > 0` be the length with `d_s = 1 + |λ|`. For every `r > 0`, every source `h` and every `F` in the
form domain of `𝔼_{r,h}`, `var_{r,h}(F) ≤ e^{χ_r d_s} 𝔼_{r,h}[|∂F|²]`."

Form. `s` enters only through `d_s`, which is replaced by `1 + |λ|`. `χ_r = ∑ₓ G_r(x)` is the susceptibility of the torus. `V` is the gradient of `F`. -/
def PoincareAtSource.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → g < ⊤ → ∀ (lam : ℝ) (n : ℕ) [NeZero n] (r : ℝ) (h : TorusField n), 0 < r →
    let μ := torusCutLaw n ε g lam r h
    let chi := ∑ x, twoPoint (torusCutLaw n ε g lam r 0) x
    ∀ F V, InFormDomain μ F V → Var[F; μ] ≤ Real.exp (chi * (1 + |lam|)) * ∫ φ, ‖V φ‖ ^ 2 ∂μ

/-- **The variance along the lengths** (intermediate statement: the second part of the proof of Lemma 15.9, lines 5869–5887). For `0 < s ≤ r`, `var_{r,h}(F) ≤ e^{χ_r d_s} 𝔼_{r,h}[var_{s,h_s}(F)]`.

The paper uses this part alone for the Ising model (line 9449: "The second part of the proof of Lemma 15.9 does not use the density of the spins, so it holds for `g = ∞` too"), so it is stated for `0 < g ≤ ∞`, for every measurable `F` in
`L²`. Lemma 15.9 follows from it and `BrascampLiebPoincare.Stmt`. -/
def VarianceAlongScales.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam : ℝ) (n : ℕ) [NeZero n] (s r : ℝ) (h : TorusField n), IsFerroParam g (-lam) → 0 < s → s ≤ r →
    let chi := ∑ x, twoPoint (torusCutLaw n ε g lam r 0) x
    ∀ F : TorusField n → ℝ, Measurable F → MemLp F 2 (torusCutLaw n ε g lam r h) →
      Var[F; torusCutLaw n ε g lam r h] ≤ Real.exp (chi * cutMass ε s) * meanCondCov n ε g lam s (ENNReal.ofReal r) h F F

/-- **The inequality of Brascamp and Lieb** (background, cited at line 5867, [BrLi, Theorem 4.1]), in the case that is used: if the quadratic part `-J` of the energy is at least one, then `var(F) ≤ 𝔼[|∂F|²]` for every source. The quartic term is
convex, so the Hessian of the energy is at least one. -/
def BrascampLiebPoincare.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ), 0 < g → g < ⊤ → (-J - 1).PosSemidef →
    ∀ F : SpinTestFunction X, Var[F.1; ferroLaw g b J h] ≤ dirichletEnergy 1 (ferroLaw g b J h) F.1

/-! ### The derivative of the flow -/

/-- **The time derivative of the covariance** (intermediate statement for Lemma 15.7: e.vol.tangent and Step 2, lines 5743–5768). Paper: with the derivative `Υ_t(x,y)` of `φ(t,x)` in the initial value `φ(0,y)`,
"`0 ≤ Υ_t(x,y) ≤ e^{-λt} e^{-tA}(x,y)`", "`-∂ₜ 𝔼[φ(0,y)φ(t,x)] = 𝔼[Υ_t(x,y)]`" and "`𝔼[Υ_t(0,0)] ≥ exp(-t(A(0,0) + λ + 3g 𝔼[φ(0)²]))`".

Form. `Υ` is eliminated: the statement is what the proof of Lemma 15.7 uses. `e^{-tA}` is the function `e^{-t s^{α/2}}` of the Laplacian of the torus. -/
def CorrelationDerivativeBounds.Stmt : Prop :=
  ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → g < ⊤ → ∀ (lam : ℝ) (n : ℕ) [NeZero n],
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : TorusSite n → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → TorusField n), IsTorusDynamics ε g lam n W φ P →
      ∀ (x y : TorusSite n) (t : ℝ), 0 < t →
        DifferentiableAt ℝ (timeCorr φ P x y) t ∧ 0 ≤ -deriv (timeCorr φ P x y) t ∧
        -deriv (timeCorr φ P x y) t ≤ Real.exp (-lam * t) * torusLaplaceKernel n (fun s => Real.exp (-t * s ^ (alphaExp ε / 2))) (x - y) ∧
        Real.exp (-t * (torusKineticKernel n ε 0 + lam + 3 * g.toReal * twoPoint (torusLaw n ε g lam 0 0) 0)) ≤ -deriv (timeCorr φ P x x) t

end Phi44Eps
