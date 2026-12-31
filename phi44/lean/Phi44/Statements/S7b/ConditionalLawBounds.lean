module

public import Phi44.Defs.S7b.ConditionalLaw
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Proposition 7.9 (`p.conditional`, paper line 1243): the conditional law
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Topology

namespace Phi44

/-- The square `|f|²_{4/3} = (∑_x |f(x)|^{4/3})^{3/2}` of the norm of `ℓ^{4/3}`. -/
noncomputable def sqNormFourThirds {N : ℕ} [NeZero N] (f : TorusField N) : ℝ :=
  (∑ x, |f x| ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ)

/-- **Proposition 7.9** (`p.conditional`, paper lines 1242–1256, proof 1196–1216).

Paper: *There are an absolute constant `C`, and `ε_0 > 0` depending on `b`, such that the following holds for every mixture `V` of
admissible energies of size at most `ε_0`, for all `φ'` and `x`.
(i) For every multiplier `ρ` and all smooth `F_1, F_2` with gradients of at most exponential growth,
`cov_V(F_1, F_2 | φ')² ≤ C E_V[|ρ ∂F_1|²_{4/3} | φ'] E_V[|ρ⁻¹ ∂F_2|²_{4/3} | φ']`.
(ii) For `s ∈ ℝ` and `F(φ) = φ(x) - E_V[φ(x) | φ']` we have `E_V[e^{sF} | φ'] ≤ e^{Cs²}`.
(iii) If `∂V(0) = 0`, then `|E_V[φ(x) | φ']| ≤ 1 + C b^{-ζ} ∑_y e^{-c₀|x-by|/b} |φ'(y)|`.*

Order of the constants: the constants of Section 7.2 before `b` (line 804), then `C` (absolute: not depending on `b`, line 592), then `b`
large, then `ε₀` depending on `b`; `θ`, `Λ'`, `ς` are chosen after `b` and the paper's `ε₀` does not depend on them, so they come last,
with any values (the proof uses only `t ≤ b⁻²θ ≤ 1` and the bounds of orders two and three).

Form of the Lean statement.
* Integrability is part of the conclusion: the normaliser is finite and positive (`HasGibbsDensity`), the law is a probability
  measure with all exponential moments of the field (so every function of at most exponential growth is integrable), and the
  functions and integrands that occur are integrable.
* In (i), `F_1`, `F_2` are only required to be differentiable, with a gradient of exponential growth (`HasExpGradient`). This is
  stronger than "smooth", and the proof of Proposition 7.11 needs it: there the factors are entries of tensor fields that are only
  differentiable, and `φ(u) ∫₀¹ ∂_uF_j(τφ) dτ` with `F_j` only twice differentiable (`IsLocalFactor`). The proof of (i) for such
  functions approximates them by convolution with a mollifier on the field space; the gradient bound is kept up to a factor
  `e^{aη}`, and dominated convergence passes to the limit.
* `|f|²_{4/3}` is `sqNormFourThirds f`; `∂V(0) = 0` is `fderiv ℝ V 0 = 0`.
* `m < M` is built into the side `b N'`. -/
def ConditionalLawBounds.Stmt : Prop :=
  ∀ᶠ c₀ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
  ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ b in atTop, ∀ᶠ ε₀ in 𝓝[>] (0 : ℝ),
    ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ Λ' ς : ℝ,
    ∀ [NeZero b], Odd b → ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ (m : ℕ) (V : TorusField (b * N') → ℝ),
    IsMixture ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N') ε₀ V → ∀ φ' : TorusField N',
      -- the normaliser is finite and positive; the law is a probability measure with exponential moments
      HasGibbsDensity (conditionalPotential b V φ') ∧ IsProbabilityMeasure (conditionalLaw b V φ') ∧
      (∀ a : ℝ, Integrable (fun φ => Real.exp (a * ‖φ‖)) (conditionalLaw b V φ')) ∧
      -- (i)
      (∀ ρ : TorusField (b * N'), IsMultiplier b c₀ ζ ρ → ∀ F₁ F₂ : TorusField (b * N') → ℝ,
        HasExpGradient F₁ → HasExpGradient F₂ →
        MemLp F₁ 2 (conditionalLaw b V φ') ∧ MemLp F₂ 2 (conditionalLaw b V φ') ∧
        Integrable (fun φ => sqNormFourThirds fun x => ρ x * sitePartial x F₁ φ) (conditionalLaw b V φ') ∧
        Integrable (fun φ => sqNormFourThirds fun x => (ρ x)⁻¹ * sitePartial x F₂ φ) (conditionalLaw b V φ') ∧
        covariance F₁ F₂ (conditionalLaw b V φ') ^ 2 ≤
          C * (∫ φ, sqNormFourThirds (fun x => ρ x * sitePartial x F₁ φ) ∂conditionalLaw b V φ') *
            ∫ φ, sqNormFourThirds (fun x => (ρ x)⁻¹ * sitePartial x F₂ φ) ∂conditionalLaw b V φ') ∧
      -- (ii)
      (∀ (x : TorusSite (b * N')) (s : ℝ),
        Integrable (fun φ => Real.exp (s * (φ x - ∫ ψ, ψ x ∂conditionalLaw b V φ'))) (conditionalLaw b V φ') ∧
        ∫ φ, Real.exp (s * (φ x - ∫ ψ, ψ x ∂conditionalLaw b V φ')) ∂conditionalLaw b V φ' ≤
          Real.exp (C * s ^ 2)) ∧
      -- (iii)
      (fderiv ℝ V 0 = 0 → ∀ x : TorusSite (b * N'),
        |∫ φ, φ x ∂conditionalLaw b V φ'| ≤
          1 + C * (b : ℝ) ^ (-ζ) * ∑ y, Real.exp (-c₀ * torusDist x (scaleSite b y) / b) * |φ' y|)

end Phi44
