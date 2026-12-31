module

public import Phi44.Defs.S7b.HelfferSjostrand
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Defs
public import Phi44.Defs.S7.Torus

/-!
# Lemma 10.3 (`l.link`, paper line 3259): one link
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ContDiff ENNReal

namespace Phi44

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The law with the energy `½⟨φ - a, Σ⁻¹(φ - a)⟩ + V(φ)` (paper, line 3260), through `gibbsLaw` (density proportional to
`e^{-energy}`); the paper's law where `HasGibbsDensity` of the energy holds, which `OneLink.Stmt` assumes for almost every
`a` under the law `ρ` of the mean. -/
def linkLaw (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ) (a : X → ℝ) : Measure (X → ℝ) :=
  gibbsLaw fun φ => (1 / 2) * ((φ - a) ⬝ᵥ (S⁻¹ *ᵥ (φ - a))) + V φ

/-- The centred Gaussian law with covariance `S` on `X → ℝ` (Mathlib's `multivariateGaussian`, transported from
`EuclideanSpace`). -/
def centredGaussian (S : Matrix X X ℝ) : Measure (X → ℝ) :=
  (multivariateGaussian 0 S).map WithLp.ofLp

/-- **Lemma 10.3** (`l.link`, paper `phi44.tex` lines 3259–3266, proof 3196–3204, setting 3181–3184, *One link*).

Paper: *Let `Σ` be positive definite on `ℝ^N`, `a ∈ ℝ^N`, `V` smooth with `V''` bounded from below; with a white noise
`ξ` consider `∂_τφ = -Σ⁻¹(φ - a) - ∇V(φ) + √2ξ` and `∂_τψ = -Σ⁻¹(ψ - a) + √2ξ`. Let `φ(0)` have the law with the energy
`½⟨φ - a, Σ⁻¹(φ - a)⟩ + V(φ)`, with finite second moments and `∇V ∈ L²` of it, let `ψ(0)` be Gaussian with mean `a` and
covariance `Σ`, and let `(φ(0), ψ(0))` be independent of `ξ`. Then `(φ(τ), ψ(τ))` is a coupling of the two laws for every
`τ ≥ 0`, and for `v ∈ ℂ^N` (e.link)
`‖⟨v, φ(τ) - ψ(τ)⟩‖ ≤ (e^{-τ/‖Σ‖} ‖|φ(0) - ψ(0)|‖ + ‖Σ‖ sup_{|u|=1} ‖⟨u, ∇V(φ(0))⟩‖) |v|.
If `a` is random, let `φ(0)` have the law above given `a`, with the moment assumptions on average over `a`, let
`ψ(0) - a` be centred Gaussian with covariance `Σ` and independent of `(a, φ(0))`, and let `ξ` be independent of
`(a, φ(0), ψ(0))`. Then (e.link) holds, `φ(τ)` has the same law given `a`, and `ψ(τ) - a` is a function of `ψ(0) - a` and
`ξ`, Gaussian with covariance `Σ`.*

Form of the Lean statement (differences, with reasons).
* **The dynamics is not stated; its value at time `τ` is.** The lemma is used once, in the proof of Theorem C (lines
  3287–3322), and only through the pair `(φ(τ), ψ(τ))`: its two conditional laws given `a`, the independence of
  `ψ(τ) - a` from `a` and from everything that `a` is a function of, and (e.link). The Lean statement asserts, for every
  `τ ≥ 0`, a Markov kernel `κ` from `a` to the joint law of `(φ(τ), ψ(τ))` with exactly these properties: the first
  marginal of `κ a` is the law with the energy above for `ρ`-almost every `a` (the paper's "the law above given `a`"), and
  the law of `ψ(τ) - a` under `κ a` is the centred Gaussian
  with covariance `Σ`, the same for every `a` (so `ψ(τ) - a` is independent of `a`, and of anything on which `a`
  depends, once `(φ(τ), ψ(τ))` is drawn from `κ a`). The dynamics of the paper started from the independent coupling
  gives such a kernel; one may use it or any other construction. Not having to formalise the white noise and the
  stochastic flow is the reason.
* **Random `a`** is the general case: `a` has a law `ρ` (`ρ` a Dirac mass is the deterministic case). The moment
  assumptions and the norms in (e.link) are on average over `a` (lower integrals, no junk values). The law with the energy
  is assumed to exist, and the first marginal is asserted, for `ρ`-almost every `a` only: for a Dirac mass `δ_a` this is the
  paper's deterministic hypothesis at the one mean `a` (the energy need not be normalisable at other means: `S = 1`,
  `V(x) = -x²/2 + 2log(1 + x²)` on `ℝ` is normalisable at `a = 0` only), and in the proof of Theorem C (lines 3293–3297)
  the law of `a` is that of `Σ_i T*φ_{i+1}` (or `δ_0` at `i = M`), at whose values the conditional law exists.
* `‖|φ(0) - ψ(0)|‖` is computed for the initial coupling of the paper: `φ(0)` with the law given `a`, `ψ(0) = a + G`
  with `G` centred Gaussian of covariance `Σ`, independent: `D² = ∫∫∫ |x - (a + y)|² dN(0,Σ)(y) dμ_a(x) dρ(a)`.
* `‖Σ‖` is replaced by any `S ≥ ‖Σ‖` (`Σ ≤ S·I` as forms): the right side of (e.link) increases with `‖Σ‖`, so the bound
  with `‖Σ‖` is the case `S = ‖Σ‖`; the proof of Theorem C uses a bound `‖Σ_i‖ ≤ C` (line 3318).
* `v` is real: for complex `v = v₁ + iv₂` the square of the left side is the sum of those for `v₁` and `v₂`, so the
  real case with the same constant gives the complex one. `u` is real for the same reason (`∇V` is real).
* "`V''` bounded from below" is `∑ f_x ∂_x∂_{x'}V f_{x'} ≥ -k|f|²`; "the law with the energy" presupposes that
  `e^{-energy}` has a finite positive normaliser (`HasGibbsDensity`: `linkLaw` is `gibbsLaw`, the zero measure
  otherwise), which is a hypothesis for `ρ`-almost every `a` (in the application it holds at every value of the mean, since
  the conditional energy `H_i(φ) + ½|Tφ - φ'|²` is in the domain of the step; the positivity of the normaliser follows from
  the integrability, `hasGibbsDensity_iff_integrable`). `V` is `C^∞` (the paper:
  smooth). -/
def OneLink.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Matrix X X ℝ) (V : (X → ℝ) → ℝ) (k : ℝ),
    S.PosDef → ContDiff ℝ ∞ V →
    (∀ φ f : X → ℝ, -k * ∑ x, f x ^ 2 ≤ ∑ x, ∑ x', f x * sitePartial x (sitePartial x' V) φ * f x') →
    ∀ (ρ : Measure (X → ℝ)) [IsProbabilityMeasure ρ],
    (∀ᵐ a ∂ρ, HasGibbsDensity fun φ =>
      (1 / 2) * ((φ - a) ⬝ᵥ (S⁻¹ *ᵥ (φ - a))) + V φ) →
    (∫⁻ a, ∫⁻ φ, ENNReal.ofReal (∑ x, φ x ^ 2) ∂linkLaw S V a ∂ρ) < ⊤ →
    (∫⁻ a, ∫⁻ φ, ENNReal.ofReal (∑ x, sitePartial x V φ ^ 2) ∂linkLaw S V a ∂ρ) < ⊤ →
    ∀ τ : ℝ, 0 ≤ τ →
      ∃ κ : Kernel (X → ℝ) ((X → ℝ) × (X → ℝ)), IsMarkovKernel κ ∧
        (∀ᵐ a ∂ρ, (κ a).map Prod.fst = linkLaw S V a) ∧
        (∀ a, (κ a).map (fun p => p.2 - a) = centredGaussian S) ∧
        ∀ Smax : ℝ, 0 < Smax → FormLE S (Smax • (1 : Matrix X X ℝ)) → ∀ v : X → ℝ,
          let D : ℝ≥0∞ := (∫⁻ a, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (∑ z, (x z - (a z + y z)) ^ 2)
            ∂centredGaussian S ∂linkLaw S V a ∂ρ) ^ (1 / 2 : ℝ)
          let s : ℝ≥0∞ := ⨆ (u : X → ℝ) (_ : ∑ z, u z ^ 2 = 1),
            (∫⁻ a, ∫⁻ φ, ENNReal.ofReal ((∑ z, u z * sitePartial z V φ) ^ 2) ∂linkLaw S V a ∂ρ) ^ (1 / 2 : ℝ)
          (∫⁻ a, ∫⁻ p, ENNReal.ofReal ((v ⬝ᵥ (p.1 - p.2)) ^ 2) ∂κ a ∂ρ) ^ (1 / 2 : ℝ) ≤
            (ENNReal.ofReal (Real.exp (-τ / Smax)) * D + ENNReal.ofReal Smax * s) *
              ENNReal.ofReal (Real.sqrt (∑ z, v z ^ 2))

end Phi44
