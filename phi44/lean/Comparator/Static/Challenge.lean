module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.Real

/-!
# The critical field and its comparison to the free field

Armstrong and Loher, *φ⁴₄*, rewritten version of 17 December 2026.

The results are at the following lines of `paper/phi44.tex`.

* Theorem A. Critical point and two-point function (line 122)
* Proposition 1.1. Susceptibility (line 137)
* Theorem B. The coupling at scale `ℓ_m` (line 160)
* Theorem C. Coupling with a Gaussian field (line 174)
* Corollary 1.2. Distance to the free field (line 185)

This file defines the lattice Gibbs measures, the critical field and its stiffness,
the coupling at block scale, the Gaussian fields, and the quadratic Wasserstein
distance on the negative Sobolev space of a cube.
-/

@[expose] public noncomputable section

namespace Phi44Comparator.Static

open MeasureTheory Filter ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology NNReal Distributions

/-! ### The lattice and its Green function -/

/-- The lattice `ℤ⁴`.

Copies `Phi44.Site`. -/
abbrev Site := Fin 4 → ℤ

/-- A real field (spin configuration) on `ℤ⁴`.

Copies `Phi44.Field`. -/
abbrev Field := Site → ℝ

/-- The unit vector `e_k` of `ℤ⁴` (line 79).

Copies `Phi44.unitVec`. -/
def unitVec (k : Fin 4) : Site := Pi.single k 1

/-- The discrete gradient `∇_kφ(x) = φ(x + e_k) − φ(x)` (line 79).

Copies `Phi44.latticeGrad`. -/
def latticeGrad (k : Fin 4) (φ : Field) (x : Site) : ℝ := φ (x + unitVec k) - φ x

/-- The Euclidean norm `|x|` of a site.

Copies `Phi44.siteNorm`. -/
def siteNorm (x : Site) : ℝ := √(∑ k, ((x k : ℝ)) ^ 2)

/-- The Euclidean norm `|p|` on `ℝ⁴ = Fin 4 → ℝ`.

Copies `Phi44.euclidNorm`. -/
def euclidNorm (p : Fin 4 → ℝ) : ℝ := √(∑ k, p k ^ 2)

/-- The pairing `p·x = ∑_k p_k x_k` of a momentum and a site.

Copies `Phi44.momentumDot`. -/
def momentumDot (p : Fin 4 → ℝ) (x : Site) : ℝ := ∑ k, p k * (x k : ℝ)

/-- The symbol `ω(p) = 2∑_{k=1}^4 (1 − cos p_k)` of `−Δ` (line 171).

Copies `Phi44.latticeSymbol`. -/
def latticeSymbol (p : Fin 4 → ℝ) : ℝ := 2 * ∑ k, (1 - Real.cos (p k))

/-- The Brillouin zone `[-π, π]⁴`.

Copies `Phi44.brillouinZone`. -/
def brillouinZone : Set (Fin 4 → ℝ) := Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi)

/-- The Green function `G₀` of `−Δ` on `ℤ⁴`, given by the Fourier integral
`(2π)^{-4} ∫_{[-π,π]⁴} cos(p·x)/ω(p) dp`. The integrand is zero at `p = 0`.

Copies `Phi44.latticeGreen`. -/
def latticeGreen (x : Site) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 4 * ∫ p in brillouinZone, Real.cos (momentumDot p x) / latticeSymbol p

/-- The Fourier transform `v̂(p) = ∑_x e^{-ip·x} v(x)` of a finitely supported `v : ℤ⁴ → ℝ` (line 171).

Copies `Phi44.latticeFourier`. -/
def latticeFourier (v : Site →₀ ℝ) (p : Fin 4 → ℝ) : ℂ :=
  v.sum fun x a => (a : ℂ) * Complex.exp (-(Complex.I * (momentumDot p x : ℂ)))

/-- The pairing `∑_x v(x) φ(x)` of a finitely supported `v` with a field.

Copies `Phi44.finsuppPairing`. -/
def finsuppPairing (v : Site →₀ ℝ) (φ : Field) : ℝ := v.sum fun x a => a * φ x

/-- The box `[-n, n]⁴ ∩ ℤ⁴`.

Copies `Phi44.box`. -/
def box (n : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-- The sites of the closed Euclidean ball of radius `r` centred at the origin.

Copies `Phi44.siteBall`. -/
def siteBall (r : ℕ) : Finset Site := (box r).filter fun x => siteNorm x ≤ r

/-- The block `{x : |x|_∞ < ℓ/2}` of side `ℓ` centred at the origin (line 151, for odd `ℓ`).

Copies `Phi44.centredBlock`. -/
def centredBlock (ℓ : ℕ) : Finset Site :=
  Fintype.piFinset fun _ => (Finset.Icc (-(ℓ : ℤ)) ℓ).filter fun z => 2 * |z| < (ℓ : ℤ)

/-- The translate `φ(· + y)` of a field.

Copies `Phi44.shiftField`. -/
def shiftField (y : Site) (φ : Field) : Field := fun x => φ (x + y)

/-! ### Gibbs measures, the free state, and susceptibility -/

/-- The field equal to `ζ` on `U` and to `η` off `U`.

Copies `Phi44.glue`. -/
def glue (U : Finset Site) (ζ : U → ℝ) (η : Field) : Field :=
  fun x => if hx : x ∈ U then ζ ⟨x, hx⟩ else η x

/-- The energy of the spins in the finite set `U`, with their bonds to the exterior neighbours (lines 76, 2701–2703), at mass
`λ`, coupling `g` and external field `h`. The bond `{x, x + e_k}` is counted at `x` if `x ∈ U`, and at `x + e_k` if only
`x + e_k ∈ U`.

Copies `Phi44.localEnergy`. -/
def localEnergy (g lam h : ℝ) (U : Finset Site) (φ : Field) : ℝ :=
  ∑ x ∈ U, ((∑ k, (latticeGrad k φ x ^ 2 / 2 +
      if x - unitVec k ∈ U then 0 else latticeGrad k φ (x - unitVec k) ^ 2 / 2)) +
    lam / 2 * φ x ^ 2 + g / 4 * φ x ^ 4 - h * φ x)

/-- The Boltzmann weight `exp(−H_U)` of the spins `ζ` in `U` with exterior `η`.

Copies `Phi44.boltzmannWeight`. -/
def boltzmannWeight (g lam h : ℝ) (U : Finset Site) (η : Field) (ζ : U → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-localEnergy g lam h U (glue U ζ η)))

/-- The Gibbs measure in the finite set `U` with exterior spins `η` (line 2703).
Its spins in `U` have density `exp(−H_U)/Z` with respect to Lebesgue measure.
It is the zero measure when the normalising integral `Z` is zero or infinite.

Copies `Phi44.specification`. -/
def specification (g lam h : ℝ) (U : Finset Site) (η : Field) : Measure Field :=
  (∫⁻ ζ, boltzmannWeight g lam h U η ζ)⁻¹ •
    (volume.withDensity (boltzmannWeight g lam h U η)).map fun ζ => glue U ζ η

/-- Gluing a finite set of spins to fixed exterior spins is measurable.

Copies `Phi44.measurable_glue`. -/
theorem measurable_glue (U : Finset Site) (η : Field) : Measurable fun ζ : U → ℝ => glue U ζ η := by
  refine Measurable.of_eval fun x => ?_
  unfold glue
  by_cases hx : x ∈ U
  · simp only [hx, dite_true]; exact measurable_pi_apply _
  · simp only [hx, dite_false]; exact measurable_const

/-- The inverse of an extended nonnegative real times that number is at most one.

Copies the private lemma `ennreal_inv_mul_le_one` in `Phi44.Defs.P1.Gibbs`. -/
theorem ennreal_inv_mul_le_one (a : ℝ≥0∞) : a⁻¹ * a ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  rcases eq_or_ne a ⊤ with rfl | ht
  · simp
  rw [ENNReal.inv_mul_cancel h0 ht]

/-- The specification is always a finite measure (of mass `1`, or `0` if the normaliser is `0` or `∞`).

Copies `Phi44.specification_isFiniteMeasure`. -/
instance specification_isFiniteMeasure (g lam h : ℝ) (U : Finset Site) (η : Field) :
    IsFiniteMeasure (specification g lam h U η) := by
  refine ⟨?_⟩
  unfold specification
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_glue U η) MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (ennreal_inv_mul_le_one _).trans_lt ENNReal.one_lt_top

/-- A Gibbs measure (DLR) of the `φ⁴` specification at mass `λ`, coupling `g`, field `h`: a probability measure with
`μ(A) = ∫ γ_U(η)(A) dμ(η)` for every finite `U` and measurable `A`.

Copies `Phi44.IsGibbs`. -/
def IsGibbs (g lam h : ℝ) (μ : Measure Field) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (U : Finset Site) (A : Set Field), MeasurableSet A → μ A = ∫⁻ η, specification g lam h U η A ∂μ

/-- Tempered (line 113): almost surely the averages of `φ²(x)` over the balls centred at the origin are bounded.

Copies `Phi44.IsTempered`. -/
def IsTempered (μ : Measure Field) : Prop :=
  ∀ᵐ φ ∂μ, ∃ C : ℝ, ∀ r : ℕ, ∑ x ∈ siteBall r, φ x ^ 2 ≤ C * (siteBall r).card

/-- A tempered Gibbs measure at `(λ, h)`.

Copies `Phi44.IsTemperedGibbs`. -/
def IsTemperedGibbs (g lam h : ℝ) (μ : Measure Field) : Prop := IsGibbs g lam h μ ∧ IsTempered μ

/-- The Gibbs measure in `box n` with zero exterior spins, at zero field.

Copies `Phi44.boxGibbs`. -/
def boxGibbs (g lam : ℝ) (n : ℕ) : Measure Field := specification g lam 0 (box n) 0

/-- `boxGibbs g λ n` as a finite measure (an element of `FiniteMeasure Field`, with the topology of weak convergence).

Copies `Phi44.boxGibbsFinite`. -/
def boxGibbsFinite (g lam : ℝ) (n : ℕ) : FiniteMeasure Field :=
  ⟨boxGibbs g lam n, specification_isFiniteMeasure g lam 0 (box n) 0⟩

/-- The spins of `φ` in the finite set `s`.

Copies `Phi44.restrictTo`. -/
def restrictTo (s : Finset Site) (φ : Field) : s → ℝ := fun x => φ x

/-- `F` is bounded by a polynomial.

Copies `Phi44.PolyBounded`. -/
def PolyBounded {s : Finset Site} (F : (s → ℝ) → ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), ∀ z, |F z| ≤ C * (1 + ∑ i, |z i|) ^ k

/-- Laws of fields converge locally with all moments (line 2705): for every continuous function `F` of finitely many spins
bounded by a polynomial, `F` is integrable (under the limit, and eventually along the sequence) and `E_n[F] → E[F]`.

Copies `Phi44.ConvergesLocallyWithMoments`. -/
def ConvergesLocallyWithMoments (μ : ℕ → Measure Field) (ν : Measure Field) : Prop :=
  ∀ (s : Finset Site) (F : (s → ℝ) → ℝ), Continuous F → PolyBounded F →
    Integrable (fun φ => F (restrictTo s φ)) ν ∧
    (∀ᶠ n in atTop, Integrable (fun φ => F (restrictTo s φ)) (μ n)) ∧
    Tendsto (fun n => ∫ φ, F (restrictTo s φ) ∂μ n) atTop (𝓝 (∫ φ, F (restrictTo s φ) ∂ν))

/-- `ν` is a probability measure to which the Gibbs measures in boxes with zero exterior spins converge locally with all
moments (line 113, lines 2705 and 2748).

Copies `Phi44.IsFreeState`. -/
def IsFreeState (g lam : ℝ) (ν : Measure Field) : Prop :=
  IsProbabilityMeasure ν ∧ ConvergesLocallyWithMoments (boxGibbs g lam) ν

/-- The free state at zero external field (line 113). It is the weak limit of the
Gibbs measures in boxes `[-n,n]⁴` with zero exterior spins when that limit exists.

Copies `Phi44.freeState`. -/
def freeState (g lam : ℝ) : Measure Field :=
  ((limUnder atTop (boxGibbsFinite g lam) : FiniteMeasure Field) : Measure Field)

/-- The susceptibility `χ(λ) = ∑_{x∈ℤ⁴} E[φ(0)φ(x)]` in the free state (line 115).
The nonnegative sum in `ℝ≥0∞` may be infinite.

Copies `Phi44.susceptibility`. -/
def susceptibility (g lam : ℝ) : ℝ≥0∞ :=
  ∑' x : Site, ENNReal.ofReal (∫ φ, φ 0 * φ x ∂freeState g lam)

/-- The stochastic order (line 2767): `μ ≤ ν` if the mean of every bounded continuous increasing function of finitely many
spins is smaller under `μ`.

Copies `Phi44.StochasticLE`. -/
def StochasticLE (μ ν : Measure Field) : Prop :=
  ∀ (s : Finset Site) (F : (s → ℝ) → ℝ), Continuous F → Monotone F → (∃ C, ∀ z, |F z| ≤ C) →
    ∫ φ, F (restrictTo s φ) ∂μ ≤ ∫ φ, F (restrictTo s φ) ∂ν

/-- The measure `γ` is the largest tempered Gibbs measure in stochastic
order at mass `λ` and zero external field (lines 117 and 2756).

Copies `Phi44.IsLargestTemperedGibbs`. -/
def IsLargestTemperedGibbs (g lam : ℝ) (γ : Measure Field) : Prop :=
  IsTemperedGibbs g lam 0 γ ∧ ∀ γ', IsTemperedGibbs g lam 0 γ' → StochasticLE γ' γ

/-! ### Critical mass, two-point function, and stiffness -/

/-- The critical mass `λ_c(g) = inf {λ : χ(λ) < ∞}` (Theorem A, line 122).

Copies `Phi44.criticalMass`. -/
def criticalMass (g : ℝ) : ℝ := sInf {lam : ℝ | susceptibility g lam < ⊤}

/-- The law `μ` of the critical field (line 148): the free state at the critical mass.

Copies `Phi44.criticalLaw`. -/
def criticalLaw (g : ℝ) : Measure Field := freeState g (criticalMass g)

/-- The two-point function `E[φ(0)φ(x)]` of the critical field (e.two, line 124).

Copies `Phi44.twoPoint`. -/
def twoPoint (g : ℝ) (x : Site) : ℝ := ∫ φ, φ 0 * φ x ∂criticalLaw g

/-- The stiffness `ν_∞(g)` (Theorem A, line 124): the limit of `(4π²|x|² E[φ(0)φ(x)])⁻¹` as `|x| → ∞`.

Copies `Phi44.stiffness`. -/
def stiffness (g : ℝ) : ℝ :=
  limUnder cofinite fun x : Site => (4 * Real.pi ^ 2 * siteNorm x ^ 2 * twoPoint g x)⁻¹

/-- The finite-volume Gibbs measures are probability measures, the free states exist,
and the susceptibility is finite exactly above the critical mass. The stiffness
is a positive limit and the reciprocal lattice symbol is integrable.

Copies `Phi44.CriticalObjectsWellDefined`. -/
structure CriticalObjectsWellDefined (g : ℝ) : Prop where
  /-- The Gibbs measures in finite sets are probability measures (finite positive normaliser, line 2703). -/
  specification_isProbability : ∀ (lam h : ℝ) (U : Finset Site) (η : Field),
    IsProbabilityMeasure (specification g lam h U η)
  /-- The free state exists at every mass: the box Gibbs measures converge to `freeState g λ`, locally with all moments. -/
  isFreeState : ∀ lam : ℝ, IsFreeState g lam (freeState g lam)
  /-- `χ(λ) < ∞ ↔ λ > λ_c` (so `criticalMass g` is the infimum of the nonempty, bounded below set `(λ_c, ∞)`). -/
  susceptibility_lt_top_iff : ∀ lam : ℝ, susceptibility g lam < ⊤ ↔ criticalMass g < lam
  /-- `ν_∞ > 0`. -/
  stiffness_pos : 0 < stiffness g
  /-- The limit defining `ν_∞` exists. -/
  tendsto_stiffness : Tendsto (fun x : Site => (4 * Real.pi ^ 2 * siteNorm x ^ 2 * twoPoint g x)⁻¹) cofinite
    (𝓝 (stiffness g))
  /-- `1/ω` is integrable on `[-π, π]⁴`, so the integral defining `G₀` exists. -/
  integrableOn_inv_latticeSymbol : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone

/-- The finite-volume Gibbs measures are probability measures and the free states
exist as weak limits with all moments. Their correlations are nonnegative,
and the susceptibility is finite exactly above the critical mass.

Copies `Phi44.CriticalLawWellDefined`. -/
structure CriticalLawWellDefined (g : ℝ) : Prop where
  /-- The Gibbs measures in finite sets are probability measures (finite positive normaliser, line 2703). -/
  specification_isProbability : ∀ (lam h : ℝ) (U : Finset Site) (η : Field),
    IsProbabilityMeasure (specification g lam h U η)
  /-- The box Gibbs measures converge weakly, so `freeState g λ` (a `limUnder`) is their limit. -/
  freeState_tendsto : ∀ lam : ℝ, ∃ ν : FiniteMeasure Field, Tendsto (boxGibbsFinite g lam) atTop (𝓝 ν)
  /-- The free state is a probability measure, the limit of the box Gibbs measures locally with all moments (line 113). -/
  isFreeState : ∀ lam : ℝ, IsFreeState g lam (freeState g lam)
  /-- The correlations of the free state are nonnegative, so `ENNReal.ofReal` in `susceptibility` clips nothing. -/
  freeState_correlations_nonnegative : ∀ (lam : ℝ) (x : Site), 0 ≤ ∫ φ, φ 0 * φ x ∂freeState g lam
  /-- `χ(λ) < ∞ ↔ λ > λ_c` (so `criticalMass g` is the infimum of the nonempty, bounded below set `(λ_c, ∞)`). -/
  susceptibility_lt_top_iff : ∀ lam : ℝ, susceptibility g lam < ⊤ ↔ criticalMass g < lam

/-! ### The coupling at block scale -/

/-- The block average `S_m = ℓ_m^{-3} ∑_{|x|_∞ < ℓ_m/2} φ(x)` with `ℓ_m = b^m` (e.tildeg, line 151).

Copies `Phi44.blockAverage`. -/
def blockAverage (b m : ℕ) (φ : Field) : ℝ :=
  ((b : ℝ) ^ m)⁻¹ ^ 3 * ∑ x ∈ centredBlock (b ^ m), φ x

/-- The unit cube `[-1/2, 1/2]⁴`.

Copies `Phi44.unitCube`. -/
def unitCube : Set (Fin 4 → ℝ) := Set.Icc (fun _ => -(1 / 2 : ℝ)) (fun _ => 1 / 2)

/-- The number `I = ∫_{ℝ⁴} (∫_{[-1/2,1/2]⁴} dy/(4π²|x−y|²))⁴ dx` (line 155).

Copies `Phi44.blockIntegral`. -/
def blockIntegral : ℝ :=
  ∫ x : Fin 4 → ℝ, (∫ y in unitCube, (4 * Real.pi ^ 2 * euclidNorm (x - y) ^ 2)⁻¹) ^ 4

/-- The inner and outer integrals defining `I` exist, and `I > 0` (line 3791).

Copies `Phi44.BlockIntegralIsFinitePositive`. -/
def BlockIntegralIsFinitePositive : Prop :=
  (∀ x : Fin 4 → ℝ, IntegrableOn (fun y => (4 * Real.pi ^ 2 * euclidNorm (x - y) ^ 2)⁻¹) unitCube) ∧
    Integrable (fun x : Fin 4 → ℝ => (∫ y in unitCube, (4 * Real.pi ^ 2 * euclidNorm (x - y) ^ 2)⁻¹) ^ 4) ∧
    0 < blockIntegral

/-- The coupling at scale `ℓ_m = b^m`: `g̃_m = −ν_∞²/(6I) (E[S_m⁴] − 3E[S_m²]²)` at the critical mass (e.tildeg, line 151).

Copies `Phi44.renormalizedCoupling`. -/
def renormalizedCoupling (g : ℝ) (b m : ℕ) : ℝ :=
  -(stiffness g ^ 2 / (6 * blockIntegral)) *
    ((∫ φ, blockAverage b m φ ^ 4 ∂criticalLaw g) - 3 * (∫ φ, blockAverage b m φ ^ 2 ∂criticalLaw g) ^ 2)

/-! ### Gaussian fields and joint translations -/

/-- The quadratic form `∑_{x,y} v(x)v(y)K(x,y)` of a kernel on a finitely supported `v`.

Copies `Phi44.gaussianQuadratic`. -/
def gaussianQuadratic (K : Site → Site → ℝ) (v : Site →₀ ℝ) : ℝ :=
  v.sum fun x a => v.sum fun y c => a * c * K x y

/-- `P` is the law of a centred Gaussian field on `ℤ⁴` with covariance `K`: `K` is symmetric with nonnegative quadratic form,
and for every finitely supported `v` the law of `∑_x v(x)ψ(x)` is the centred normal law with variance
`∑_{x,y} v(x)v(y)K(x,y)`.

Copies `Phi44.IsCenteredGaussianField`. -/
def IsCenteredGaussianField (P : Measure Field) (K : Site → Site → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ x y, K x y = K y x) ∧
    ∀ v : Site →₀ ℝ, 0 ≤ gaussianQuadratic K v ∧
      P.map (finsuppPairing v) = gaussianReal 0 (Real.toNNReal (gaussianQuadratic K v))

/-- The covariance `cov(φ(x), φ(y))` of the critical field.

Copies `Phi44.criticalCovariance`. -/
def criticalCovariance (g : ℝ) (x y : Site) : ℝ :=
  (∫ φ, φ x * φ y ∂criticalLaw g) - (∫ φ, φ x ∂criticalLaw g) * (∫ φ, φ y ∂criticalLaw g)

/-- The simultaneous translation of three fields by `y`.

Copies `Phi44.shiftTriple`. -/
def shiftTriple (y : Site) (t : Field × Field × Field) : Field × Field × Field :=
  (shiftField y t.1, shiftField y t.2.1, shiftField y t.2.2)

/-- A law of three fields invariant under the simultaneous translations of `ℤ⁴`.

Copies `Phi44.IsShiftInvariant`. -/
def IsShiftInvariant (P : Measure (Field × Field × Field)) : Prop :=
  ∀ y : Site, P.map (shiftTriple y) = P

/-! ### The rescaled field and the continuum free field -/

/-- `Φ_R(x) = R φ(⌊Rx⌋)` for `x ∈ ℝ⁴` (line 182).

Copies `Phi44.rescaledField`. -/
def rescaledField (R : ℝ) (φ : Field) (x : Fin 4 → ℝ) : ℝ := R * φ (fun k => ⌊R * x k⌋)

/-- The closed cube `{a + ℓ O y : y ∈ [0,1]⁴}` of side `ℓ`, with corner `a` and orientation `O`.

Copies `Phi44.cube`. -/
def cube (a : Fin 4 → ℝ) (side : ℝ) (O : Matrix.orthogonalGroup (Fin 4) ℝ) : Set (Fin 4 → ℝ) :=
  (fun y => a + side • (O : Matrix (Fin 4) (Fin 4) ℝ).mulVec y) '' Set.Icc 0 1

/-- The interior of `Q`, as an open set.

Copies `Phi44.interiorOpens`. -/
def interiorOpens (Q : Set (Fin 4 → ℝ)) : Opens (Fin 4 → ℝ) := ⟨interior Q, isOpen_interior⟩

/-- `C_c^∞(Q)`: smooth functions with compact support in the interior of `Q`.

Copies `Phi44.TestFn`. -/
abbrev TestFn (Q : Set (Fin 4 → ℝ)) := 𝓓(interiorOpens Q, ℝ)

/-- The integrand `e^{-iq·x} u(x)` of the Fourier transform.

Copies `Phi44.fourierIntegrand`. -/
def fourierIntegrand (u : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℂ :=
  Complex.exp (-(Complex.I * ((∑ k, q k * x k : ℝ) : ℂ))) * (u x : ℂ)

/-- The Fourier transform `û(q) = ∫_{ℝ⁴} e^{-iq·x} u(x) dx` (line 3368). A Bochner integral; integrability is asserted by the
statements that read it (`ContinuumObjectsWellDefined`).

Copies `Phi44.fourierR4`. -/
def fourierR4 (u : (Fin 4 → ℝ) → ℝ) (q : Fin 4 → ℝ) : ℂ :=
  ∫ x, fourierIntegrand u q x

/-- The norm of `H^s(ℝ⁴)`: `‖u‖² = (2π)^{-4} ∫ (1 + |q|²)^s |û(q)|² dq` (line 3368).

Copies `Phi44.sobolevNorm`. -/
def sobolevNorm (s : ℝ) (u : (Fin 4 → ℝ) → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 4) *
      ∫⁻ q, ENNReal.ofReal ((1 + euclidNorm q ^ 2) ^ s) * ‖fourierR4 u q‖ₑ ^ 2) ^ (1 / 2 : ℝ)

/-- `U` is an element of `H^{-s}(Q)`: a linear functional on `C_c^∞(Q)` bounded for the norm of `H^s(ℝ⁴)` (line 182).

Copies `Phi44.IsSobolevDualElement`. -/
def IsSobolevDualElement {Q : Set (Fin 4 → ℝ)} (s : ℝ) (U : TestFn Q → ℝ) : Prop :=
  IsLinearMap ℝ U ∧ ∃ C : ℝ≥0, ∀ u : TestFn Q, ENNReal.ofReal |U u| ≤ (C : ℝ≥0∞) * sobolevNorm s u

/-- The zero functional is linear and bounded for the Sobolev norm.

Copies `Phi44.isSobolevDualElement_zero`. -/
theorem isSobolevDualElement_zero {Q : Set (Fin 4 → ℝ)} (s : ℝ) :
    IsSobolevDualElement (Q := Q) s (fun _ => 0) :=
  ⟨⟨fun _ _ => by simp, fun _ _ => by simp⟩, 0, fun _ => by simp⟩

/-- `H^{-s}(Q)`, the dual of the closure of `C_c^∞(Q)` in `H^s(ℝ⁴)` (line 182), as the bounded linear functionals on
`C_c^∞(Q)`.

Copies `Phi44.SobolevDual`. -/
def SobolevDual (s : ℝ) (Q : Set (Fin 4 → ℝ)) : Type :=
  {U : TestFn Q → ℝ // IsSobolevDualElement s U}

/-- The zero element of `H^{-s}(Q)` is the zero functional.

Copies the `Zero` instance for `Phi44.SobolevDual`. -/
instance {s : ℝ} {Q : Set (Fin 4 → ℝ)} : Zero (SobolevDual s Q) := ⟨⟨fun _ => 0, isSobolevDualElement_zero s⟩⟩

/-- The values `U(u)` of an element of `H^{-s}(Q)` on the test functions.

Copies `Phi44.evalDual`. -/
def evalDual {s : ℝ} {Q : Set (Fin 4 → ℝ)} (U : SobolevDual s Q) : TestFn Q → ℝ := U.1

/-- The σ-algebra of `H^{-s}(Q)` is generated by the evaluations.

Copies the `MeasurableSpace` instance for `Phi44.SobolevDual`. -/
instance {s : ℝ} {Q : Set (Fin 4 → ℝ)} : MeasurableSpace (SobolevDual s Q) :=
  MeasurableSpace.comap evalDual inferInstance

/-- `‖U − V‖²_{H^{-s}(Q)} = sup_u (U(u) − V(u))² / ‖u‖²_{H^s}`.

Copies `Phi44.sobolevDualDistSq`. -/
def sobolevDualDistSq {s : ℝ} {Q : Set (Fin 4 → ℝ)} (U V : SobolevDual s Q) : ℝ≥0∞ :=
  ⨆ u : TestFn Q, ENNReal.ofReal ((U.1 u - V.1 u) ^ 2) / sobolevNorm s u ^ 2

/-- `π` is a coupling of `P₁` and `P₂`.

Copies `Phi44.IsCoupling`. -/
def IsCoupling {α : Type*} [MeasurableSpace α] (π : Measure (α × α)) (P₁ P₂ : Measure α) : Prop :=
  IsProbabilityMeasure π ∧ π.map Prod.fst = P₁ ∧ π.map Prod.snd = P₂

/-- The quadratic Wasserstein distance for the norm of `H^{-s}(Q)` (line 190):
`(inf_π E_π ‖U − V‖²_{H^{-s}(Q)})^{1/2}` over the couplings `π` of `P₁` and `P₂`.

Copies `Phi44.dualWasserstein2`. -/
def dualWasserstein2 {s : ℝ} {Q : Set (Fin 4 → ℝ)} (P₁ P₂ : Measure (SobolevDual s Q)) : ℝ≥0∞ :=
  (⨅ (π : Measure (SobolevDual s Q × SobolevDual s Q)) (_ : IsCoupling π P₁ P₂),
      ∫⁻ z, sobolevDualDistSq z.1 z.2 ∂π) ^ (1 / 2 : ℝ)

/-- The pairing `u ↦ ∫ Φ_R(x) u(x) dx` of the rescaled field with the test functions of `Q` (line 190).

Copies `Phi44.rescaledPairing`. -/
def rescaledPairing (R : ℝ) (Q : Set (Fin 4 → ℝ)) (φ : Field) (u : TestFn Q) : ℝ :=
  ∫ x, rescaledField R φ x * u x

/-- The rescaled field in `H^{-s}(Q)` acts on test functions by `u ↦ ∫ Φ_R u`.
The definition returns zero if this pairing fails to be a bounded linear functional.

Copies `Phi44.rescaledDual`. -/
def rescaledDual (s R : ℝ) (Q : Set (Fin 4 → ℝ)) (φ : Field) : SobolevDual s Q :=
  open Classical in
  if h : IsSobolevDualElement s (rescaledPairing R Q φ) then ⟨rescaledPairing R Q φ, h⟩ else 0

/-- The variance `⟨u, [ν(−Δ)]^{-1}u⟩ = (2π)^{-4} ∫ |û(q)|² / (ν|q|²) dq` of the Gaussian free field of covariance
`[ν(−Δ)]^{-1}` on `ℝ⁴` tested against `u` (lines 190, 3368), in `ℝ≥0∞`.

Copies `Phi44.gffVariance`. -/
def gffVariance (ν : ℝ) (u : (Fin 4 → ℝ) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 4) * ∫⁻ q, ‖fourierR4 u q‖ₑ ^ 2 / ENNReal.ofReal (ν * euclidNorm q ^ 2)

/-- `P` is the law in `Q` of the Gaussian free field on `ℝ⁴` of covariance `[ν(−Δ)]^{-1}` (line 190), as a law on `H^{-s}(Q)`:
a probability measure under which every `U(u)` is centred Gaussian with variance `⟨u, [ν(−Δ)]^{-1}u⟩`.

Copies `Phi44.IsContinuumGFFLaw`. -/
def IsContinuumGFFLaw {s : ℝ} {Q : Set (Fin 4 → ℝ)} (ν : ℝ) (P : Measure (SobolevDual s Q)) : Prop :=
  IsProbabilityMeasure P ∧ ∀ u : TestFn Q, P.map (fun U => U.1 u) = gaussianReal 0 (gffVariance ν u).toNNReal

/-- Every test function has an integrable Fourier integrand and a finite
variance under the continuum Gaussian free field.

Copies `Phi44.ContinuumObjectsWellDefined`. -/
def ContinuumObjectsWellDefined (ν : ℝ) (Q : Set (Fin 4 → ℝ)) : Prop :=
  ∀ u : TestFn Q, (∀ q, Integrable (fourierIntegrand u q)) ∧ gffVariance ν u < ⊤

/-! ### The five results -/

open Real

/-- **Theorem A. Critical point and two-point function** (`paper/phi44.tex`, line 122).

The susceptibility is finite exactly above the critical mass, and the spontaneous
magnetisation is positive below it. The tempered Gibbs measure is unique at
and above the critical mass.
The critical two-point function has the stated logarithmic correction, and
the critical mass and stiffness have the stated small-coupling expansions.

Copies `Phi44.CriticalTwoPoint.Stmt`. -/
def TheoremA : Prop :=
  ∃ g₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
    CriticalObjectsWellDefined g ∧
    (∀ lam : ℝ, criticalMass g ≤ lam → ∃! γ : Measure Field, IsTemperedGibbs g lam 0 γ) ∧
    (∀ lam : ℝ, susceptibility g lam < ⊤ ↔ criticalMass g < lam) ∧
    (∀ lam : ℝ, lam < criticalMass g →
      (∃ γ : Measure Field, IsLargestTemperedGibbs g lam γ) ∧
      ∀ γ : Measure Field, IsLargestTemperedGibbs g lam γ → 0 < ∫ φ, φ 0 ∂γ) ∧
    0 < stiffness g ∧
    (∃ Cg R₀ : ℝ, ∀ x : Site, R₀ ≤ siteNorm x →
      |4 * π ^ 2 * stiffness g * siteNorm x ^ 2 * twoPoint g x - (1 + 1 / (54 * log (siteNorm x)))| ≤
        Cg * log (log (siteNorm x)) / log (siteNorm x) ^ 2) ∧
    |criticalMass g - (-3 * g * latticeGreen 0)| ≤ C * g ^ 2 ∧
    |stiffness g - (1 + g / (48 * π ^ 2))| ≤ C * g ^ 2

/-- **Proposition 1.1. Susceptibility** (`paper/phi44.tex`, line 137).

The susceptibility diverges as `(c_g + o(1)) |log(λ − λ_c)|^{1/3} / (λ − λ_c)`
as `λ ↓ λ_c`, with the stated small-coupling asymptotic for `c_g`.

Copies `Phi44.SusceptibilityAsymptotics.Stmt`. -/
def Proposition11 : Prop :=
  ∃ g₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
    CriticalLawWellDefined g ∧ ∃ cg : ℝ,
      |cg - (9 * g / (16 * π ^ 2)) ^ (1 / 3 : ℝ)| ≤ C * g * (9 * g / (16 * π ^ 2)) ^ (1 / 3 : ℝ) ∧
      (∀ᶠ lam in 𝓝[>] criticalMass g, susceptibility g lam ≠ ⊤) ∧
      Tendsto (fun lam => (susceptibility g lam).toReal * (lam - criticalMass g) /
          |log (lam - criticalMass g)| ^ (1 / 3 : ℝ))
        (𝓝[>] criticalMass g) (𝓝 cg)

/-- **Theorem B. The coupling at scale `ℓ_m`** (`paper/phi44.tex`, line 160).

For fixed sufficiently large odd `b` and sufficiently small coupling `g`,
the coupling at scale `ℓ_m = b^m` is eventually positive and strictly
decreasing. It satisfies the second-order recursion and the asymptotic
formula with leading term `8π²/(9 log ℓ_m)`.

Copies `Phi44.BlockCouplingFlow.Stmt`. -/
def TheoremB : Prop :=
  BlockIntegralIsFinitePositive ∧
  ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → Odd b →
    ∃ C > (0 : ℝ), ∃ g₀ > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
      CriticalObjectsWellDefined g ∧ ∃ m₀ : ℕ,
        (∀ m : ℕ, m₀ ≤ m →
          0 < renormalizedCoupling g b m ∧
          renormalizedCoupling g b (m + 1) < renormalizedCoupling g b m ∧
          |renormalizedCoupling g b (m + 1) -
              (renormalizedCoupling g b m - 9 * log b / (8 * π ^ 2) * renormalizedCoupling g b m ^ 2)| ≤
            C * renormalizedCoupling g b m ^ 3) ∧
        ∃ Cg : ℝ, ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m →
          |renormalizedCoupling g b m - 8 * π ^ 2 / (9 * log ((b : ℝ) ^ m))| ≤
            Cg * log (log ((b : ℝ) ^ m)) / log ((b : ℝ) ^ m) ^ 2

/-- **Theorem C. Coupling with a Gaussian field** (`paper/phi44.tex`, line 174).

A translation-invariant coupling on a single probability space gives the
stated Fourier bound on the error for each of the two Gaussian fields.

Copies `Phi44.GaussianCouplingBound.Stmt`. -/
def TheoremC : Prop :=
  ∃ g₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
    CriticalObjectsWellDefined g ∧ ∃ P : Measure (Field × Field × Field),
      IsProbabilityMeasure P ∧ IsShiftInvariant P ∧
      P.map Prod.fst = criticalLaw g ∧
      IsCenteredGaussianField (P.map fun t => t.2.1) (fun x y => (stiffness g)⁻¹ * latticeGreen (x - y)) ∧
      IsCenteredGaussianField (P.map fun t => t.2.2) (criticalCovariance g) ∧
      ∀ v : Site →₀ ℝ,
        let rhs : ℝ≥0∞ := ENNReal.ofReal C * ∫⁻ p in brillouinZone,
          ENNReal.ofReal (‖latticeFourier v p‖ ^ 2 / latticeSymbol p *
            ((g⁻¹ + log (2 + (euclidNorm p)⁻¹)) ^ 2)⁻¹)
        (∫⁻ t, ENNReal.ofReal (finsuppPairing v (t.1 - t.2.1) ^ 2) ∂P) ≤ rhs ∧
        (∫⁻ t, ENNReal.ofReal (finsuppPairing v (t.1 - t.2.2) ^ 2) ∂P) ≤ rhs

/-- **Corollary 1.2. Distance to the free field** (`paper/phi44.tex`, line 185).

The law of the rescaled critical field and the continuum Gaussian free field
in each cube of side at least one satisfy the two quadratic Wasserstein
bounds for the norm of `H^{-s}(Q)` when `1 < s < 2`.

Copies `Phi44.WassersteinFreeField.Stmt`. -/
def Corollary12 : Prop :=
  ∃ g₀ > (0 : ℝ), ∀ s : ℝ, 1 < s → s < 2 → ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ g : ℝ, 0 < g → g ≤ g₀ → CriticalObjectsWellDefined g ∧ ∃ R₀ : ℝ,
      ∀ (a : Fin 4 → ℝ) (side : ℝ) (O : Matrix.orthogonalGroup (Fin 4) ℝ), 1 ≤ side →
        let Q := cube a side O
        ContinuumObjectsWellDefined (stiffness g) Q ∧
        (∀ R : ℝ, 0 < R →
          (∀ (φ : Field) (u : TestFn Q), Integrable fun x => rescaledField R φ x * u x) ∧
          (∀ φ : Field, IsSobolevDualElement s (rescaledPairing R Q φ)) ∧
          AEMeasurable (rescaledDual s R Q) (criticalLaw g)) ∧
        (∃ P : Measure (SobolevDual s Q), IsContinuumGFFLaw (stiffness g) P) ∧
        ∀ P : Measure (SobolevDual s Q), IsContinuumGFFLaw (stiffness g) P →
          (∀ R : ℝ, 1 ≤ R →
            dualWasserstein2 ((criticalLaw g).map (rescaledDual s R Q)) P ≤
              ENNReal.ofReal (C * √(volume Q).toReal * ((g⁻¹ + log R)⁻¹ + R ^ (1 - s)))) ∧
          (∀ R : ℝ, R₀ ≤ R →
            ENNReal.ofReal (c * √(volume Q).toReal * (g⁻¹ + log R)⁻¹) ≤
              dualWasserstein2 ((criticalLaw g).map (rescaledDual s R Q)) P)

/-- Theorem A, Proposition 1.1, Theorems B and C, and Corollary 1.2 of Armstrong and Loher. -/
theorem main : TheoremA ∧ Proposition11 ∧ TheoremB ∧ TheoremC ∧ Corollary12 := sorry

end Phi44Comparator.Static
