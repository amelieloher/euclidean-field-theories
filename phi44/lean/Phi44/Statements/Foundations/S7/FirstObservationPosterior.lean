module

public import Phi44.Defs.S7.FirstEnergy
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Background: the law of the spins given the first observation (paper lines 910–916, 2280–2282)
-/

@[expose] public section

open scoped Matrix
open MeasureTheory ProbabilityTheory

namespace Phi44

/-- **Background** (paper lines 910–916, the proof of `p.entry`: "Given the spins `s`, the observation `φ_0` is Gaussian with
mean `Bs` and covariance `B/64` … the gradient term of (e.gibbs) cancels"; line 2282, in the proof of `l.shoot`: "Under the law
of a spin given `φ_0(x) = u`, proportional to `e^{-32(s-u)² - λs²/2 - gs⁴/4}`"). Not a numbered statement.

On the torus of side `L`, with `g > 0` and any bare mass `λ`: the Gibbs density is integrable, every posterior density is
integrable (the normalisers of `torusGibbs` and `firstPosterior` are finite, and positive as the densities are),
and the joint law of the spins `s` and the first observation `φ_0 = Bs + ξ` disintegrates over the law of `φ_0` into the
posteriors `firstPosterior L λ g u`: for every bounded measurable `F` of the spins and the observation,
`E[F(s, φ_0)] = ∫ (∫ F(s, u) dP_u(s)) d(law of φ_0)(u)`.

Proof: the completed square of line 912, `32⟨φ_0 - Bs, B⁻¹(φ_0 - Bs)⟩ + ½⟨s, (-Δ)s⟩ = 32⟨φ_0, (B⁻¹ - 1)φ_0⟩ + 32|φ_0 - s|²`,
and the Lebesgue density of the Gaussian `N(0, B/64)` (not in Mathlib; `GibbsLaw.quadratic.Stmt` of `Fnd/Gaussian` states it).
The marginal identity of
`FirstEnergyAdmissible.Stmt` does not determine the posterior (an independent coupling has the same marginals), so this
statement is separate. Form: `L` need not be even (the identities hold on every torus). -/
def FirstObservationPosterior.Stmt : Prop :=
  ∀ (L : ℕ) [NeZero L] (mass g : ℝ), 0 < g →
    Integrable (fun s : TorusField L => Real.exp (-gibbsEnergy L mass g s)) ∧
    (∀ u : TorusField L, Integrable (fun s : TorusField L =>
      Real.exp (∑ x, (-32 * (s x - u x) ^ 2 - mass / 2 * s x ^ 2 - g / 4 * s x ^ 4)))) ∧
    ∀ F : TorusField L × TorusField L → ℝ, Measurable F → (∃ c : ℝ, ∀ p, |F p| ≤ c) →
      (∫ p, F (p.1, smoothing L *ᵥ p.1 + p.2) ∂((torusGibbs L mass g).prod (noiseLaw L))) =
        ∫ u, (∫ s, F (s, u) ∂firstPosterior L mass g u) ∂firstObservationLaw L mass g

/-- The law of one spin `s` given `φ_0(x) = u` (paper line 2280: "Under the law of a spin given `φ_0(x) = u`, proportional to
`e^{-32(s-u)² - λs²/2 - gs⁴/4}`"; line 910): the probability measure on `ℝ` with this density with respect to Lebesgue measure
(`Measure.tilted`; the zero measure if the density is not integrable: `FirstObservationPosterior.site.Stmt`
asserts the integrability where it is read). -/
noncomputable def singleSiteFirstPosterior (mass g u : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).tilted (fun s => -32 * (s - u) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4)

/-- **Background** (paper lines 910–916, proof of `p.entry`: "the spins are integrated out site by site"; lines 2280–2282, Step 1
of the proof of `l.shoot`: "Under the law of a spin given `φ_0(x) = u`, proportional to `e^{-32(s-u)² - λs²/2 - gs⁴/4}` … At
`g = 0` this law is Gaussian with mean `ϑu` and variance `ϑ/64`", `ϑ = (1 + λ/64)⁻¹`). Not a numbered statement.
* (`g > 0`, any bare mass `λ`) the one-site density is integrable, and the law of the spin at `x` under the posterior
  `firstPosterior L λ g u` is `singleSiteFirstPosterior λ g (u(x))` (the posterior is a product over the sites);
* (`g = 0`, `λ > -64`) the one-site density is integrable and the law is the Gaussian of mean `64u/(64 + λ) = ϑu` and variance
  `1/(64 + λ) = ϑ/64` (completing the square: the exponent is `-(64 + λ)(s - 64u/(64 + λ))²/2` plus a constant).
The second part is the zero-coupling calculation from which the shooting proof expands `v''` in `g` (line 2280). It is stated
at the one-site level, not for the torus Gibbs measure, which at `g = 0` and `λ ≤ 0` has a non-integrable constant mode.
-/
def FirstObservationPosterior.site.Stmt : Prop :=
  (∀ (L : ℕ) [NeZero L] (mass g : ℝ), 0 < g → ∀ (u : TorusField L) (x : TorusSite L),
    Integrable (fun s : ℝ => Real.exp (-32 * (s - u x) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4)) ∧
    (firstPosterior L mass g u).map (fun s => s x) = singleSiteFirstPosterior mass g (u x)) ∧
  ∀ (mass u : ℝ), -64 < mass →
    Integrable (fun s : ℝ => Real.exp (-32 * (s - u) ^ 2 - mass / 2 * s ^ 2)) ∧
      singleSiteFirstPosterior mass 0 u =
        gaussianReal (64 * u / (64 + mass)) (Real.toNNReal ((64 + mass)⁻¹))

end Phi44
