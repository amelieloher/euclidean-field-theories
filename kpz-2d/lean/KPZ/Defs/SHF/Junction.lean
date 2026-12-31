module

public import KPZ.Defs.Products
public import KPZ.Defs.Sec08
public import KPZ.Statements.Sec08.Removal

/-!
# The path measures of a removal and the quantity `Λ_J` (SHF paper, Section 3)

Source: `paper-shf/sections/03-junction.tex`, Section 3.1 ("The setting of a removal",
(e.ratio), (e.Lambda)) and Section 3.5 (the measure `𝐌^I` before normalisation); the gain and the
law of the path are (e.G.omega) of Section 2.

For a (possibly random) law of ends `ω = ν ω'` (a Markov kernel `ν` from the sample space), an
active set `I` and times `s < t`:
* `SHF.pathMeasure … I s t ν ω'` is `𝐌^I(dX) = ∬ 𝒲_{I∩[s,t]}(X) P^{x,y}_{s,t}(dX) ω(dx,dy)`,
  the measure on paths before normalisation; its total mass is `e^{G^I_{s,t}[ω]} = mass …`
  (Definition 8.1 of the original paper);
* `SHF.pathLaw … I s t ν ω'` is the law of the path `𝐏^I = e^{-G^I} 𝐌^I` of (e.G.omega).
  Where the mass is `0` or `∞` it is `0` (`⊤⁻¹ = 0`, `0⁻¹ • 0 = 0`); the statements assume (R2),
  under which the mass is almost surely positive and finite.
* `SHF.junctionProfile … I s t ν a b ω'` is `Λ_J` of (e.Lambda) for `J = [a, b]`, `ς = (b-a)/2`,
  with `J₀ = middleHalf a b = [a + ς/2, b - ς/2]`:
  `Λ_J = ∬ (ℓ_{ς/2}(z)² + ℓ_{ς/2}(z')²) 𝐏^{I∖J₀}(dX) 𝐏^{I∖J₀}(dX')`, where `z, z'` are the
  values of `X - X'` at the two ends of `J₀` and `ℓ_a = logProfile d l a`
  (`ℓ_a(x) = 1 + log₊(√a/(ε + |x|_L))`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF

variable (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The measure on paths before normalisation,
`𝐌^I(dX) = ∬ 𝒲_{I∩[s,t]}(X) P^{x,y}_{s,t}(dX) ω(dx,dy)` (SHF paper, Section 3.5, display before
Proposition 3.4). Its total mass is `mass η d v ξ I s t ν ω = e^{G^I_{s,t}[ω]}`. -/
def pathMeasure (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) (ω : Ω) : Measure Path :=
  ((bridgeKernel s t ∘ₖ ν) ω).withDensity fun X =>
    ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω)

/-- The law of the path `𝐏^I_{s,t}[ω] = e^{-G^I_{s,t}[ω]} 𝐌^I` of (e.G.omega) (SHF paper,
Section 2), with `e^{G^I_{s,t}[ω]} = mass η d v ξ I s t ν ω`. -/
def pathLaw (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) (ω : Ω) : Measure Path :=
  (mass η d v ξ I s t ν ω)⁻¹ • pathMeasure η d v ξ I s t ν ω

/-- `Λ_J` of (e.Lambda) (SHF paper, Section 3.1), for `J = [a, b]` and the removal of its middle
half `J₀ = middleHalf a b = [a + (b-a)/4, b - (b-a)/4]`: with `ς = (b-a)/2`,
`Λ_J = ∬ (ℓ_{ς/2}(X_{a₀} - X'_{a₀})² + ℓ_{ς/2}(X_{b₀} - X'_{b₀})²) 𝐏^{I∖J₀}(dX) 𝐏^{I∖J₀}(dX')`,
where `a₀ = a + ς/2`, `b₀ = b - ς/2` are the ends of `J₀`, and `ℓ = logProfile d l`
(`|x|_L` is the distance to the lattice `lattice l`, and `|x|` on the plane). -/
def junctionProfile (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (s t : ℝ)
    (ν : Kernel Ω (Plane × Plane)) (a b : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ p : Path × Path, ENNReal.ofReal
      (logProfile d l ((b - a) / 4) (p.1 (a + (b - a) / 4) - p.2 (a + (b - a) / 4)) ^ 2 +
        logProfile d l ((b - a) / 4) (p.1 (b - (b - a) / 4) - p.2 (b - (b - a) / 4)) ^ 2)
    ∂((pathLaw η d v ξ (I \ middleHalf a b) s t ν ω).prod
      (pathLaw η d v ξ (I \ middleHalf a b) s t ν ω))

end KPZ.SHF
