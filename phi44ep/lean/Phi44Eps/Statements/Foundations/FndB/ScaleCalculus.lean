module

public import Phi44Eps.Statements.Foundations.FndB.Energies
public import Phi44Eps.Defs.S16.Sizes

/-!
# The calculus along the scales

Background for Sections 15, 16 and 20 (paper `paper/phi44eps.tex`, lines 5871–5881, 6467–6476, 9203–9213; survey rows B11, B17). As `t` decreases, the observation `h_t` of a chain is a diffusion, and `𝔼[F | h_t] = f_t(h_t)`
with `f_t(k) = 𝔼_{t,k}[F]` is a martingale. The paper uses this through the identity for the variance (stated in `S15/VariationalStatements` and `S16/Noise`) and once through the inequality of Burkholder, Davis and Gundy
(line 9212). No stochastic integral is needed: the function `f_t Z_t` solves the heat equation e.heatflow, and an integration by parts gives `ScaleFunctional.Stmt` for every function `Ψ(f_t(h_t))`. With `Ψ(x) = x²` this is the
identity for the variance, and with `Ψ(x) = (x - m)⁴` it is a differential inequality that replaces the inequality of Burkholder, Davis and Gundy (`ScaleFourthMoment.Stmt`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix ContDiff

namespace Phi44Eps

/-- `f_t(k) = 𝔼_{t,k}[F]` for a function `F` of the field `φ` and of the observation `h_s`, `s ≤ t`: the mean of `F` for the base `(t,k)`. -/
def scaleMean (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam s : ℝ) (F : TorusField N × TorusField N → ℝ) (t : ℝ) (k : TorusField N) : ℝ :=
  ∫ p, F p ∂torusObsPairLaw N ε g lam s (.ofReal t) k

/-- `|K_t^{1/2} ∂f_t(k)|²`, with the gradient in `k`. -/
def scaleGradientSq (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam s : ℝ) (F : TorusField N × TorusField N → ℝ) (t : ℝ) (k : TorusField N) : ℝ :=
  sqNorm (halfSmoothMatrix N t *ᵥ spinGradient (scaleMean N ε g lam s F t) k)

/-- `F` grows at most exponentially. -/
def HasExpGrowth {E : Type*} [Norm E] (F : E → ℝ) : Prop := ∃ C : ℝ, ∀ p, |F p| ≤ C * Real.exp (C * ‖p‖)

/-- **The formula of Itô along the scales** (background; lines 5871–5881). Let `(R,h)` be a base, let `0 < s < r ≤ r' ≤ R` with `r' < ∞`, let `F` be a measurable function of `(φ, h_s)` which grows at most exponentially, and let `Ψ`
be of class `C²`, with a second derivative that grows at most polynomially. Then `f_t` is smooth for `t > s`, and
`𝔼[Ψ(f_r(h_r))] - 𝔼[Ψ(f_{r'}(h_{r'}))] = ½ ∫_r^{r'} α d_t 𝔼[Ψ''(f_t(h_t)) |K_t^{1/2} ∂f_t(h_t)|²] dt/t`.
All integrals are asserted to converge. For a function of `φ` alone the condition `s < r` is no restriction. -/
def ScaleFunctional.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : TorusField N) (s r r' : ℝ), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → IsChainBase R h →
    0 < s → s < r → r ≤ r' → .ofReal r' ≤ R →
    ∀ (F : TorusField N × TorusField N → ℝ) (Ψ : ℝ → ℝ), Measurable F → HasExpGrowth F → ContDiff ℝ 2 Ψ → (∃ (C : ℝ) (p : ℕ), ∀ x, |deriv (deriv Ψ) x| ≤ C * (1 + |x|) ^ p) →
      let f := scaleMean N ε g lam s F
      let G := fun t k => deriv (deriv Ψ) (f t k) * scaleGradientSq N ε g lam s F t k
      (∀ t ∈ Icc r r', ContDiff ℝ ∞ (f t) ∧ Integrable (fun k => Ψ (f t k)) (torusObsLaw N ε g lam t R h) ∧ Integrable (G t) (torusObsLaw N ε g lam t R h)) ∧
      IntervalIntegrable (fun t => alphaExp ε * cutMass ε t / t * ∫ k, G t k ∂torusObsLaw N ε g lam t R h) volume r r' ∧
      ∫ k, Ψ (f r k) ∂torusObsLaw N ε g lam r R h - ∫ k, Ψ (f r' k) ∂torusObsLaw N ε g lam r' R h =
        1 / 2 * ∫ t in r..r', alphaExp ε * cutMass ε t / t * ∫ k, G t k ∂torusObsLaw N ε g lam t R h

/-- **The fourth moment along the scales** (replaces the inequality of Burkholder, Davis and Gundy and Minkowski's inequality at line 9212). Let `(R,h)` be a base with `R < ∞`, and let `F` be a measurable function of `h_s`, `s < R`,
which grows at most exponentially. If `α d_t t⁻¹ 𝔼[|K_t^{1/2} ∂f_t(h_t)|⁴]^{1/2} ≤ q(t)` for `s < t < R` with an integrable function `q`, then
`𝔼[(F(h_s) - 𝔼[F(h_s)])⁴]^{1/2} ≤ 3 ∫_s^R q(t) dt`.

The constant: with `y(r) = 𝔼[(f_r(h_r) - f_R(h))⁴]` and `Ψ(x) = (x - f_R(h))⁴`, `ScaleFunctional.Stmt` and the Cauchy–Schwarz inequality give `-y'(r) ≤ 6 y(r)^{1/2} q(r)`, so `-(y^{1/2})' ≤ 3q`. -/
def ScaleFourthMoment.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam s R : ℝ) (h : TorusField N), 0 ≤ ε → ε ≤ 1 / 5 → IsFerroParam g (-lam) → 0 < s → s < R →
    ∀ (F : TorusField N → ℝ) (q : ℝ → ℝ), Measurable F → HasExpGrowth F → IntegrableOn q (Ioo s R) →
      (∀ t ∈ Ioo s R, alphaExp ε * cutMass ε t / t * √(∫ k, scaleGradientSq N ε g lam s (fun p => F p.2) t k ^ 2 ∂torusObsLaw N ε g lam t (.ofReal R) h) ≤ q t) →
      let μ := torusObsLaw N ε g lam s (.ofReal R) h
      Integrable (fun k => (F k - ∫ k', F k' ∂μ) ^ 4) μ ∧ √(∫ k, (F k - ∫ k', F k' ∂μ) ^ 4 ∂μ) ≤ 3 * ∫ t in Ioo s R, q t

end Phi44Eps
