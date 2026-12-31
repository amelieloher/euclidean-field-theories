module

public import Phi44.Defs.S7.Energy
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The torus Gibbs measure, the first observation and the first energy (paper, lines 76, 396, 899–916)

On the torus of side `L` (level `0`):

* `gibbsEnergy L λ g φ = ∑_x (½|∇φ(x)|² + (λ/2)φ(x)² + (g/4)φ(x)⁴)`, the energy of `e.gibbs` (line 76) on the torus.
* `torusGibbs L λ g`: the Gibbs measure on the torus, the probability measure with density proportional to
  `exp(-gibbsEnergy)` with respect to Lebesgue measure (`Measure.tilted`; it is the zero measure if `exp(-gibbsEnergy)` is not
  integrable, which does not happen for `g > 0`).
* `noiseLaw L`: the centred Gaussian law with covariance `B/64` (line 396), transported from `EuclideanSpace` to
  `TorusField L`. (`Mathlib`'s `multivariateGaussian` is a Dirac mass if the covariance is not positive semidefinite;
  `Background/ReferenceInvertible` states that `B` is positive definite.)
* `firstObservationLaw L λ g`: the law of `φ_0 = Bφ + ξ` with `φ` Gibbs and `ξ` independent of law `noiseLaw` (line 396:
  "`φ_0 = (1 + Δ/64)φ` plus a Gaussian noise of covariance `(1 + Δ/64)/64`").
* `singleSitePotential λ g u = v(u) = -log ∫ e^{-32(s-u)² - λs²/2 - gs⁴/4} ds` and
  `firstEnergy L λ g φ = H_0(φ) = ½⟨φ, (-Δ)B⁻¹φ⟩ + ∑_x v(φ(x))` (line 901).
* `firstPosterior L λ g u`: the law of the spins given the first observation `φ_0 = u`, the product over the sites of the laws
  with densities proportional to `e^{-32(s-u(x))² - λs²/2 - gs⁴/4}` (lines 910–916, 2282: "under the law of a spin given
  `φ_0(x) = u`, proportional to `e^{-32(s-u)² - λs²/2 - gs⁴/4}`"); a `Measure.tilted` of Lebesgue measure.

Normalisers. `torusGibbs`, `firstObservationLaw` and `firstPosterior` are the zero measure, and
`singleSitePotential` is `-log 0 = 0`, where the density is not integrable; every statement that reads them concludes the
integrability (or has it as a hypothesis the paper states). For `g > 0` all these densities are integrable.
-/

@[expose] public section

open scoped Matrix
open MeasureTheory ProbabilityTheory

namespace Phi44

variable (L : ℕ) [NeZero L]

/-- The energy of `e.gibbs` (paper line 76) on the torus of side `L`:
`∑_x (½|∇φ(x)|² + (λ/2)φ(x)² + (g/4)φ(x)⁴)` with `|∇φ(x)|² = ∑_k (φ(x + e_k) - φ(x))²`. -/
noncomputable def gibbsEnergy (mass g : ℝ) (φ : TorusField L) : ℝ :=
  ∑ x, ((1 / 2) * ∑ k, torusGrad L φ x k ^ 2 + mass / 2 * φ x ^ 2 + g / 4 * φ x ^ 4)

/-- The Gibbs measure of `e.gibbs` on the torus of side `L`, with bare mass `λ = mass` and coupling `g`: the probability measure with
density `exp(-gibbsEnergy)/Z` with respect to Lebesgue measure. -/
noncomputable def torusGibbs (mass g : ℝ) : Measure (TorusField L) :=
  (volume : Measure (TorusField L)).tilted fun φ => -gibbsEnergy L mass g φ

/-- The centred Gaussian law with covariance `B/64` on the fields of the torus of side `L` (paper line 396). -/
noncomputable def noiseLaw : Measure (TorusField L) :=
  (multivariateGaussian 0 ((64 : ℝ)⁻¹ • smoothing L)).map WithLp.ofLp

/-- The law of the first observation `φ_0 = Bφ + ξ`, where `φ` has the law `torusGibbs L mass g` and `ξ`, independent of `φ`,
the law `noiseLaw L` (paper line 396). -/
noncomputable def firstObservationLaw (mass g : ℝ) : Measure (TorusField L) :=
  ((torusGibbs L mass g).prod (noiseLaw L)).map fun p => smoothing L *ᵥ p.1 + p.2

/-- The single-site potential `v(u) = -log ∫ e^{-32(s-u)² - λs²/2 - gs⁴/4} ds` (paper line 901). -/
noncomputable def singleSitePotential (mass g u : ℝ) : ℝ :=
  -Real.log (∫ s : ℝ, Real.exp (-32 * (s - u) ^ 2 - mass / 2 * s ^ 2 - g / 4 * s ^ 4))

/-- The first energy `H_0(φ) = ½⟨φ, (-Δ)B⁻¹φ⟩ + ∑_x v(φ(x))` (paper line 901). -/
noncomputable def firstEnergy (mass g : ℝ) (φ : TorusField L) : ℝ :=
  (1 / 2) * φ ⬝ᵥ ((-laplacian L * (smoothing L)⁻¹) *ᵥ φ) + ∑ x, singleSitePotential mass g (φ x)

/-- The law of the spins `s` given the first observation `φ_0 = u` (paper lines 910–916, 2282): the probability measure on the
fields of the torus of side `L` with density proportional to `∏_x e^{-32(s(x)-u(x))² - λs(x)²/2 - gs(x)⁴/4}`. Given `s`, `φ_0`
is Gaussian with mean `Bs` and covariance `B/64`; completing the square (line 912) cancels the gradient term of `e.gibbs` and
leaves these independent one-site factors. -/
noncomputable def firstPosterior (mass g : ℝ) (u : TorusField L) : Measure (TorusField L) :=
  (volume : Measure (TorusField L)).tilted fun s => ∑ x, (-32 * (s x - u x) ^ 2 - mass / 2 * s x ^ 2 - g / 4 * s x ^ 4)

end Phi44
