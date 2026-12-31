module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Equilibrium dynamics, Gaussian integration by parts, and finite-length coefficients

Armstrong and Loher, *φ⁴₄*, rewritten version of 17 December 2026.

* Theorem D, “Equilibrium dynamics” (`paper/phi44.tex`, line 209).
* Theorem E, “Approximate Gaussian integration by parts” (`paper/phi44.tex`, line 254).
* Proposition 1.3, “Stiffness and mobility at length `R`” (`paper/phi44.tex`, line 229).

This file defines the critical field and its Langevin dynamics, the tested paths of the limiting linear equation, the
closed gradient and its Dirichlet form with the mean gradient removed, and the Fourier–Laplace symbol for the stiffness
and mobility at length `R`.
-/

@[expose] public noncomputable section

namespace Phi44Comparator.Dynamics

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology NNReal SchwartzMap Laplacian

/-! ### The lattice and the spins -/

/-- The lattice `ℤ⁴`.

Copied from `Phi44.Site`. -/
abbrev Site := Fin 4 → ℤ

/-- A real field (spin configuration) on `ℤ⁴`.

Copied from `Phi44.Field`. -/
abbrev Field := Site → ℝ

/-- The unit vector `e_k` of `ℤ⁴` (line 79).

Copied from `Phi44.unitVec`. -/
def unitVec (k : Fin 4) : Site := Pi.single k 1

/-- The discrete gradient `∇_kφ(x) = φ(x + e_k) − φ(x)` (line 79).

Copied from `Phi44.latticeGrad`. -/
def latticeGrad (k : Fin 4) (φ : Field) (x : Site) : ℝ := φ (x + unitVec k) - φ x

/-- The lattice Laplacian `Δφ(x) = ∑_k (φ(x+e_k) + φ(x−e_k) − 2φ(x))`, so that `−Δ = ∇*∇` (line 79).

Copied from `Phi44.latticeLaplacian`. -/
def latticeLaplacian (φ : Field) (x : Site) : ℝ :=
  ∑ k, (φ (x + unitVec k) + φ (x - unitVec k) - 2 * φ x)

/-- The Euclidean norm `|x|` of a site.

Copied from `Phi44.siteNorm`. -/
def siteNorm (x : Site) : ℝ := √(∑ k, ((x k : ℝ)) ^ 2)

/-- The Euclidean norm `|p|` on `ℝ⁴ = Fin 4 → ℝ`.

Copied from `Phi44.euclidNorm`. -/
def euclidNorm (p : Fin 4 → ℝ) : ℝ := √(∑ k, p k ^ 2)

/-- The pairing `p·x = ∑_k p_k x_k` of a momentum and a site.

Copied from `Phi44.momentumDot`. -/
def momentumDot (p : Fin 4 → ℝ) (x : Site) : ℝ := ∑ k, p k * (x k : ℝ)

/-- The symbol `ω(p) = 2∑_{k=1}^4 (1 − cos p_k)` of `−Δ` (line 171).

Copied from `Phi44.latticeSymbol`. -/
def latticeSymbol (p : Fin 4 → ℝ) : ℝ := 2 * ∑ k, (1 - Real.cos (p k))

/-- The Brillouin zone `[-π, π]⁴`.

Copied from `Phi44.brillouinZone`. -/
def brillouinZone : Set (Fin 4 → ℝ) := Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi)

/-- The box `[-n, n]⁴ ∩ ℤ⁴`.

Copied from `Phi44.box`. -/
def box (n : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-! ### The Gibbs measure, the free state, and the critical mass -/

/-- The field equal to `ζ` on `U` and to `η` off `U`.

Copied from `Phi44.glue`. -/
def glue (U : Finset Site) (ζ : U → ℝ) (η : Field) : Field :=
  fun x => if hx : x ∈ U then ζ ⟨x, hx⟩ else η x

/-- The energy of the spins in the finite set `U`, with their bonds to the exterior neighbours (lines 76, 2701–2703), at mass
`λ`, coupling `g` and external field `h`. The bond `{x, x + e_k}` is counted at `x` if `x ∈ U`, and at `x + e_k` if only
`x + e_k ∈ U`.

Copied from `Phi44.localEnergy`. -/
def localEnergy (g lam h : ℝ) (U : Finset Site) (φ : Field) : ℝ :=
  ∑ x ∈ U, ((∑ k, (latticeGrad k φ x ^ 2 / 2 +
      if x - unitVec k ∈ U then 0 else latticeGrad k φ (x - unitVec k) ^ 2 / 2)) +
    lam / 2 * φ x ^ 2 + g / 4 * φ x ^ 4 - h * φ x)

/-- The Boltzmann weight `exp(−H_U)` of the spins `ζ` in `U` with exterior `η`.

Copied from `Phi44.boltzmannWeight`. -/
def boltzmannWeight (g lam h : ℝ) (U : Finset Site) (η : Field) (ζ : U → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-localEnergy g lam h U (glue U ζ η)))

/-- The Gibbs measure in the finite set `U` with exterior spins `η` (line 2703).
On `ℝ^U` it has density `exp(−H_U)/Z` with respect to Lebesgue measure.

Copied from `Phi44.specification`. -/
def specification (g lam h : ℝ) (U : Finset Site) (η : Field) : Measure Field :=
  (∫⁻ ζ, boltzmannWeight g lam h U η ζ)⁻¹ •
    (volume.withDensity (boltzmannWeight g lam h U η)).map fun ζ => glue U ζ η

/-- The full field is a measurable function of the spins in the finite set `U`.

Copied from `Phi44.measurable_glue`. -/
theorem measurable_glue (U : Finset Site) (η : Field) : Measurable fun ζ : U → ℝ => glue U ζ η := by
  refine Measurable.of_eval fun x => ?_
  unfold glue
  by_cases hx : x ∈ U
  · simp only [hx, dite_true]; exact measurable_pi_apply _
  · simp only [hx, dite_false]; exact measurable_const

/-- The normalising factor times the total Boltzmann weight is at most one.

Copied from `Phi44.ennreal_inv_mul_le_one`. -/
theorem ennreal_inv_mul_le_one (a : ℝ≥0∞) : a⁻¹ * a ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  rcases eq_or_ne a ⊤ with rfl | ht
  · simp
  rw [ENNReal.inv_mul_cancel h0 ht]

/-- The specification is always a finite measure (of mass `1`, or `0` if the normaliser is `0` or `∞`).

Copied from `Phi44.specification_isFiniteMeasure`. -/
instance specification_isFiniteMeasure (g lam h : ℝ) (U : Finset Site) (η : Field) :
    IsFiniteMeasure (specification g lam h U η) := by
  refine ⟨?_⟩
  unfold specification
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_glue U η) MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (ennreal_inv_mul_le_one _).trans_lt ENNReal.one_lt_top

/-- The Gibbs measure in `box n` with zero exterior spins, at zero field.

Copied from `Phi44.boxGibbs`. -/
def boxGibbs (g lam : ℝ) (n : ℕ) : Measure Field := specification g lam 0 (box n) 0

/-- `boxGibbs g λ n` as a finite measure (an element of `FiniteMeasure Field`, with the topology of weak convergence).

Copied from `Phi44.boxGibbsFinite`. -/
def boxGibbsFinite (g lam : ℝ) (n : ℕ) : FiniteMeasure Field :=
  ⟨boxGibbs g lam n, specification_isFiniteMeasure g lam 0 (box n) 0⟩

/-- The spins of `φ` in the finite set `s`.

Copied from `Phi44.restrictTo`. -/
def restrictTo (s : Finset Site) (φ : Field) : s → ℝ := fun x => φ x

/-- `F` is bounded by a polynomial.

Copied from `Phi44.PolyBounded`. -/
def PolyBounded {s : Finset Site} (F : (s → ℝ) → ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), ∀ z, |F z| ≤ C * (1 + ∑ i, |z i|) ^ k

/-- Laws of fields converge locally with all moments (line 2705): for every continuous function `F` of finitely many spins
bounded by a polynomial, `F` is integrable (under the limit, and eventually along the sequence) and `E_n[F] → E[F]`.

Copied from `Phi44.ConvergesLocallyWithMoments`. -/
def ConvergesLocallyWithMoments (μ : ℕ → Measure Field) (ν : Measure Field) : Prop :=
  ∀ (s : Finset Site) (F : (s → ℝ) → ℝ), Continuous F → PolyBounded F →
    Integrable (fun φ => F (restrictTo s φ)) ν ∧
    (∀ᶠ n in atTop, Integrable (fun φ => F (restrictTo s φ)) (μ n)) ∧
    Tendsto (fun n => ∫ φ, F (restrictTo s φ) ∂μ n) atTop (𝓝 (∫ φ, F (restrictTo s φ) ∂ν))

/-- `ν` is a probability measure to which the Gibbs measures in boxes with zero exterior spins converge locally with all
moments (line 113, lines 2705 and 2748).

Copied from `Phi44.IsFreeState`. -/
def IsFreeState (g lam : ℝ) (ν : Measure Field) : Prop :=
  IsProbabilityMeasure ν ∧ ConvergesLocallyWithMoments (boxGibbs g lam) ν

/-- The free state (line 113), the weak limit of the box Gibbs measures with zero exterior spins at zero field.

Copied from `Phi44.freeState`. -/
def freeState (g lam : ℝ) : Measure Field :=
  ((limUnder atTop (boxGibbsFinite g lam) : FiniteMeasure Field) : Measure Field)

/-- The susceptibility `χ(λ) = ∑_{x∈ℤ⁴} E[φ(0)φ(x)]` in the free state (line 115).
The nonnegative sum is taken in `ℝ≥0∞`.

Copied from `Phi44.susceptibility`. -/
def susceptibility (g lam : ℝ) : ℝ≥0∞ :=
  ∑' x : Site, ENNReal.ofReal (∫ φ, φ 0 * φ x ∂freeState g lam)

/-- The critical mass `λ_c(g) = inf {λ : χ(λ) < ∞}` (Theorem A, line 122).

Copied from `Phi44.criticalMass`. -/
def criticalMass (g : ℝ) : ℝ := sInf {lam : ℝ | susceptibility g lam < ⊤}

/-- The law `μ` of the critical field (line 148): the free state at the critical mass.

Copied from `Phi44.criticalLaw`. -/
def criticalLaw (g : ℝ) : Measure Field := freeState g (criticalMass g)

/-- The box measures are probabilities and converge to the free state with all moments. The free state has
nonnegative correlations, and its susceptibility is finite exactly above the critical mass.

Copied from `Phi44.CriticalLawWellDefined`. -/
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

/-! ### The stiffness of the critical field -/

/-- The two-point function `E[φ(0)φ(x)]` of the critical field (e.two, line 124).

Copied from `Phi44.twoPoint`. -/
def twoPoint (g : ℝ) (x : Site) : ℝ := ∫ φ, φ 0 * φ x ∂criticalLaw g

/-- The stiffness `ν_∞(g)` (Theorem A, line 124): the limit of `(4π²|x|² E[φ(0)φ(x)])⁻¹` as `|x| → ∞`.

Copied from `Phi44.stiffness`. -/
def stiffness (g : ℝ) : ℝ :=
  limUnder cofinite fun x : Site => (4 * Real.pi ^ 2 * siteNorm x ^ 2 * twoPoint g x)⁻¹

/-- The stiffness `ν_∞` is positive and the large-distance limit defining it exists.

Copied from `Phi44.StiffnessDefined`. -/
def StiffnessDefined (g : ℝ) : Prop :=
  0 < stiffness g ∧
    Tendsto (fun x : Site => (4 * Real.pi ^ 2 * siteNorm x ^ 2 * twoPoint g x)⁻¹) cofinite (𝓝 (stiffness g))

/-- The conditions for the finite-volume Gibbs measures, the free state, the critical mass, the positive
stiffness limit, and integrability of the reciprocal of the lattice symbol.

Copied from `Phi44.CriticalObjectsWellDefined`. -/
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
  /-- `1/ω` is integrable on `[-π, π]⁴`, so the integral defining `G₀` is not a junk value. -/
  integrableOn_inv_latticeSymbol : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone

/-! ### The closed gradient and the mobility -/

section

open scoped ContDiff InnerProductSpace

variable (μ : Measure Field)

/-- `L²(μ)`, real.

Copied from `Phi44.L2`. -/
abbrev L2 := Lp ℝ 2 μ

/-- `ℓ²(ℤ⁴)`, real.

Copied from `Phi44.Ell2`. -/
abbrev Ell2 := lp (fun _ : Site => ℝ) 2

/-- The vector fields `L²(μ; ℓ²(ℤ⁴))`.

Copied from `Phi44.VecL2`. -/
abbrev VecL2 := Lp Ell2 2 μ

/-- `F` is a smooth function of finitely many spins with compact support: `F(φ) = f(φ(s₁), …, φ(sₙ))` (line 245).

Copied from `Phi44.IsSmoothCylinder`. -/
def IsSmoothCylinder (F : Field → ℝ) : Prop :=
  ∃ (n : ℕ) (s : Fin n → Site) (f : (Fin n → ℝ) → ℝ),
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ F = fun φ => f fun i => φ (s i)

/-- The partial derivative `∂ₓF(φ)` of a function of the field in the spin at `x`.

Copied from `Phi44.spinPartial`. -/
noncomputable def spinPartial (F : Field → ℝ) (x : Site) (φ : Field) : ℝ :=
  deriv (fun r : ℝ => F (Function.update φ x (φ x + r))) 0

/-- The pairs `(F, ∂F)` in `L²(μ) × L²(μ;ℓ²)` of the smooth functions of finitely many spins (classes of representatives).

Copied from `Phi44.cylinderGraph`. -/
def cylinderGraph : Set (L2 μ × VecL2 μ) :=
  {p | ∃ F, IsSmoothCylinder F ∧ (p.1 : Field → ℝ) =ᵐ[μ] F ∧
    ∀ᵐ φ ∂μ, ∀ x, (p.2 φ : Site → ℝ) x = spinPartial F x φ}

/-- The graph of the closed gradient `∂` (line 245): the closure of the graph of the gradient on smooth functions of finitely
many spins. `(F, V) ∈ gradGraph μ` means `F ∈ dom ∂` and `∂F = V`.

Copied from `Phi44.gradGraph`. -/
noncomputable def gradGraph : Submodule ℝ (L2 μ × VecL2 μ) :=
  (Submodule.span ℝ (cylinderGraph μ)).topologicalClosure

/-- The closure of the gradient is an operator: no pair `(0, V)` with `V ≠ 0` in its graph.

Copied from `Phi44.GradientClosable`. -/
def GradientClosable : Prop :=
  ∀ V : VecL2 μ, ((0 : L2 μ), V) ∈ gradGraph μ → V = 0

/-- The domain of `∂`.

Copied from `Phi44.gradDomain`. -/
noncomputable def gradDomain : Submodule ℝ (L2 μ) :=
  (gradGraph μ).map (LinearMap.fst ℝ (L2 μ) (VecL2 μ))

/-- The mean `𝔼[V] ∈ ℓ²(ℤ⁴)` of a square-integrable vector field for a finite measure.

Copied from `Phi44.meanGrad`. -/
noncomputable def meanGrad [IsFiniteMeasure μ] (V : VecL2 μ) : Ell2 :=
  ∫ φ, V φ ∂μ

/-- `V − 𝔼[V]`, the vector field with its mean removed (line 249).

Copied from `Phi44.centredField`. -/
noncomputable def centredField [IsFiniteMeasure μ] (V : VecL2 μ) : VecL2 μ :=
  V - Lp.const 2 μ (meanGrad μ V)

/-- The spins `φ(x)` as elements of `L²(μ)` (those that are square integrable).

Copied from `Phi44.spinSet`. -/
def spinSet : Set (L2 μ) :=
  {F | ∃ x : Site, (F : Field → ℝ) =ᵐ[μ] fun φ => φ x}

/-- The closed span of the spins (line 245).

Copied from `Phi44.spinSpan`. -/
noncomputable def spinSpan : ClosedSubmodule ℝ (L2 μ) :=
  (Submodule.span ℝ (spinSet μ)).closure

/-- `Π`, the orthogonal projection of `L²(μ)` on the closed span of the spins (line 245).

Copied from `Phi44.linearPart`. -/
noncomputable def linearPart : L2 μ →L[ℝ] L2 μ :=
  (spinSpan μ).toSubmodule.starProjection

/-- The form domain `dom ∂ ∩ ker Π` of the form `F ↦ ‖∂F − 𝔼[∂F]‖²` (line 251).

Copied from `Phi44.slowFormDomain`. -/
noncomputable def slowFormDomain : Submodule ℝ (L2 μ) :=
  gradDomain μ ⊓ (spinSpan μ).toSubmoduleᗮ

/-- `F ∈ dom ℬ` and `ℬF = H`, where `ℬ` is the operator in `ker Π` of the form `q(F) = ‖∂F − 𝔼[∂F]‖²` (lines 247–251):
`F` lies in the form domain, `H` in its closure, and `q(F, G) = ⟨H, G⟩` for every `G` of the form domain, where
`q(F, G) = ⟨∂F − 𝔼[∂F], ∂G − 𝔼[∂G]⟩` is the polar form. When the gradient is closable (`GradientClosable`) and the form is
closed and densely defined in `ker Π` (line 251), this is the graph of the self-adjoint operator of the form.

Copied from `Phi44.SlowOperatorApply`. -/
def SlowOperatorApply [IsFiniteMeasure μ] (F H : L2 μ) : Prop :=
  F ∈ (spinSpan μ).toSubmoduleᗮ ∧ H ∈ (slowFormDomain μ).topologicalClosure ∧
    ∃ V : VecL2 μ, (F, V) ∈ gradGraph μ ∧
      ∀ G W, (G, W) ∈ gradGraph μ → G ∈ (spinSpan μ).toSubmoduleᗮ →
        ⟪centredField μ V, centredField μ W⟫_ℝ = ⟪H, G⟫_ℝ

/-- The range of the spectral projection of `ℬ` on `[0, a]` for `a ≥ 0` is described by
`F ∈ dom ℬⁿ` and `‖ℬⁿF‖ ≤ aⁿ‖F‖` for all natural powers, with `u n = ℬⁿF`.

Copied from `Phi44.InSlowSpectralRange`. -/
def InSlowSpectralRange [IsFiniteMeasure μ] (a : ℝ) (F : L2 μ) : Prop :=
  ∃ u : ℕ → L2 μ, u 0 = F ∧ ∀ n, SlowOperatorApply μ (u n) (u (n + 1)) ∧ ‖u n‖ ≤ a ^ n * ‖F‖

/-- The ratios `‖∂F‖² / ‖∂ΠF‖²` over `F ∈ dom ∂` with `∂ΠF ≠ 0` (line 270).

Copied from `Phi44.mobilityRatios`. -/
def mobilityRatios : Set ℝ :=
  {r | ∃ F V W, (F, V) ∈ gradGraph μ ∧ (linearPart μ F, W) ∈ gradGraph μ ∧ W ≠ 0 ∧ r = ‖V‖ ^ 2 / ‖W‖ ^ 2}

/-- The mobility `η_∞` (line 270), the infimum of `‖∂F‖²/‖∂ΠF‖²` over `F ∈ dom ∂` with
`∂ΠF ≠ 0`. It depends only on the measure.

Copied from `Phi44.mobility`. -/
noncomputable def mobility : ℝ :=
  sInf (mobilityRatios μ)

end

/-- The mobility `η_∞(g)` of the critical field (Theorem D, line 209; line 270): `mobility (criticalLaw g)`.

Copied from `Phi44.criticalMobility`. -/
def criticalMobility (g : ℝ) : ℝ :=
  mobility (criticalLaw g)

/-! ### White noise -/

/-- `ξ` is a white noise of intensity `ν` under `P`: for `h ∈ L²(ν)`, `ξ(h)` is centred Gaussian with variance `∫ h² dν`, and
`ξ` is a.s. linear on `L²(ν)`.

Copied from `Phi44.IsWhiteNoise`. -/
structure IsWhiteNoise {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] (ν : Measure T)
    (ξ : (T → ℝ) → Ω → ℝ) (P : Measure Ω) : Prop where
  hasLaw : ∀ h : T → ℝ, MemLp h 2 ν → HasLaw (ξ h) (gaussianReal 0 (∫ t, h t ^ 2 ∂ν).toNNReal) P
  linear : ∀ (a : ℝ) (h k : T → ℝ), MemLp h 2 ν → MemLp k 2 ν →
    ξ (a • h + k) =ᵐ[P] fun ω => a * ξ h ω + ξ k ω

/-- The test functions of a white noise of intensity `ν`: the functions in `L²(ν)`.

Copied from `Phi44.NoiseTest`. -/
abbrev NoiseTest {T : Type*} [MeasurableSpace T] (ν : Measure T) := {h : T → ℝ // MemLp h 2 ν}

/-- The values of `ξ` on `L²(ν)`, as one random element of `NoiseTest ν → ℝ` (product σ-algebra).

Copied from `Phi44.noiseLpCoordinates`. -/
def noiseLpCoordinates {T Ω : Type*} [MeasurableSpace T] (ν : Measure T) (ξ : (T → ℝ) → Ω → ℝ) (ω : Ω) :
    NoiseTest ν → ℝ :=
  fun h => ξ h.1 ω

/-- The intensity `Leb|_{[0,∞)} ⊗ counting` of white noise on `[0,∞) × ℤ⁴` (line 201).

Copied from `Phi44.latticeNoiseIntensity`. -/
def latticeNoiseIntensity : Measure (ℝ × Site) :=
  (volume.restrict (Set.Ici (0 : ℝ))).prod Measure.count

/-- The continuum space `ℝ⁴` (Euclidean).

Copied from `Phi44.Space`. -/
abbrev Space := EuclideanSpace ℝ (Fin 4)

/-- The intensity `Leb|_{[0,∞)} ⊗ Leb` of white noise on `[0,∞) × ℝ⁴` (line 206).

Copied from `Phi44.continuumNoiseIntensity`. -/
def continuumNoiseIntensity : Measure (ℝ × Space) :=
  (volume.restrict (Set.Ici (0 : ℝ))).prod volume

/-- `1_{[0,t] × {x}}`, so that `ξ(1_{[0,t]×{x}})` is the Brownian motion `B_x(t) = ∫₀ᵗ ξ(s,x) ds`.

Copied from `Phi44.timeSiteIndicator`. -/
def timeSiteIndicator (t : ℝ) (x : Site) : ℝ × Site → ℝ :=
  (Set.Icc 0 t ×ˢ {x}).indicator 1

/-! ### The critical Langevin dynamics -/

section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The drift `Δφ − mφ − gφ³` of e.langevin (line 199), with the mass `m` in place of `λ_c`.

Copied from `Phi44.langevinDrift`. -/
def langevinDrift (m g : ℝ) (φ : Field) (x : Site) : ℝ :=
  latticeLaplacian φ x - m * φ x - g * φ x ^ 3

/-- The size `∑ₓ e^{-|x|} sup_{0≤t'≤t} φ(t',x)²` of a path up to time `t` (Lemma 13.1, line 4465), in `[0,∞]`.

Copied from `Phi44.weightedPathSize`. -/
def weightedPathSize (φ : ℝ → Field) (t : ℝ) : ℝ≥0∞ :=
  ∑' x, ENNReal.ofReal (Real.exp (-siteNorm x)) * ⨆ s ∈ Set.Icc 0 t, ENNReal.ofReal (φ s x ^ 2)

/-- `φ` is a solution of the Langevin equation `∂_tφ = Δφ − mφ − gφ³ + √2ξ` (e.langevin, line 199) with initial law `μ`
independent of the white noise `ξ` on `[0,∞) × ℤ⁴`, in the uniqueness class of Lemma 13.1 (line 4465).
The equation holds in integral form: `φ(t,x) = φ(0,x) + ∫₀ᵗ (Δφ − mφ − gφ³)(s,x) ds + √2 B_x(t)` with
`B_x(t) = ξ(1_{[0,t]×{x}})`, a.s. at each fixed time `t ≥ 0` and site `x`. The equation holds at all nonnegative times on one
full-measure event when `B_x` is taken in its continuous version (the one defined by the equation itself).

Copied from `Phi44.IsLangevinSolution`. -/
structure IsLangevinSolution (m g : ℝ) (μ : Measure Field) (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field)
    (P : Measure Ω) : Prop where
  noise : IsWhiteNoise latticeNoiseIntensity ξ P
  initial_law : HasLaw (φ 0) μ P
  indep : IndepFun (φ 0) (noiseLpCoordinates latticeNoiseIntensity ξ) P
  continuous : ∀ᵐ ω ∂P, ∀ x, ContinuousOn (fun t => φ t ω x) (Set.Ici 0)
  growth : ∀ᵐ ω ∂P, ∀ t, weightedPathSize (fun s => φ s ω) t < ⊤
  integral_eq : ∀ t, 0 ≤ t → ∀ x, ∀ᵐ ω ∂P,
    φ t ω x = φ 0 ω x + (∫ s in (0 : ℝ)..t, langevinDrift m g (φ s ω) x) + √2 * ξ (timeSiteIndicator t x) ω

/-- `φ` is a solution of the Langevin dynamics e.langevin at the critical mass `λ_c(g)` (line 199), driven by the white noise
`ξ` on `[0,∞) × ℤ⁴`, whose initial field is the critical field independent of `ξ` (line 201), in the class of Lemma 13.1.

Copied from `Phi44.IsCriticalLangevin`. -/
def IsCriticalLangevin (g : ℝ) (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field) (P : Measure Ω) : Prop :=
  IsLangevinSolution (criticalMass g) g (criticalLaw g) ξ φ P

end

/-! ### The linear dynamics and convergence of the tested paths -/

section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Real Schwartz test functions on `ℝ⁴`.

Copied from `Phi44.SchwartzTestFn`. -/
abbrev SchwartzTestFn := 𝓢(Space, ℝ)

/-- Real tempered distributions on `ℝ⁴`.

Copied from `Phi44.RealDistribution`. -/
abbrev RealDistribution := SchwartzTestFn →L[ℝ] ℝ

/-- The covariance `⟨f, [ν(−Δ)]^{-1} h⟩` of the Gaussian free field on `ℝ⁴` (line 206),
using the kernel `1/(4π²|x−y|²)` of `(−Δ)^{-1}`.

Copied from `Phi44.freeFieldCovariance`. -/
def freeFieldCovariance (ν : ℝ) (f h : SchwartzTestFn) : ℝ :=
  ν⁻¹ * ∫ x : Space, ∫ y : Space, f x * h y / (4 * Real.pi ^ 2 * ‖x - y‖ ^ 2)

/-- `(s, y) ↦ 1_{[0,t]}(s) f(y)`, so that `ξ(1_{[0,t]} ⊗ f) = ∫₀ᵗ ξ(s)[f] ds`.

Copied from `Phi44.timeTestFn`. -/
def timeTestFn (t : ℝ) (f : SchwartzTestFn) : ℝ × Space → ℝ :=
  fun z => (Set.Icc 0 t).indicator 1 z.1 * f z.2

/-- `Φ` is a (weak) solution of the linear dynamics `∂_tΦ = ηνΔΦ + √(2η)ξ` (e.linear, line 204) driven by the white noise
`ξ` on `[0,∞) × ℝ⁴`, with `Φ(0)` a Gaussian free field of covariance `[ν(−Δ)]^{-1}` independent of `ξ` (line 206), `η, ν > 0`:
outside one null set the tested paths `t ↦ Φ(t)[f]` are continuous on `[0,∞)` for every `f`, and for every test function `f` and
`t ≥ 0`, a.s., `Φ(t)[f] = Φ(0)[f] + ∫₀ᵗ Φ(s)[ηνΔf] ds + √(2η) ξ(1_{[0,t]} ⊗ f)`.

Copied from `Phi44.IsLinearSolution`. -/
structure IsLinearSolution (η ν : ℝ) (ξ : (ℝ × Space → ℝ) → Ω → ℝ) (Φ : ℝ → Ω → RealDistribution)
    (P : Measure Ω) : Prop where
  mobility_pos : 0 < η
  stiffness_pos : 0 < ν
  noise : IsWhiteNoise continuumNoiseIntensity ξ P
  initial_gaussian : IsGaussianProcess (fun (f : SchwartzTestFn) ω => Φ 0 ω f) P
  initial_mean : ∀ f, ∫ ω, Φ 0 ω f ∂P = 0
  initial_covariance : ∀ f h, ∫ ω, Φ 0 ω f * Φ 0 ω h ∂P = freeFieldCovariance ν f h
  indep : IndepFun (fun ω (f : SchwartzTestFn) => Φ 0 ω f) (noiseLpCoordinates continuumNoiseIntensity ξ) P
  continuous : ∀ᵐ ω ∂P, ∀ f, ContinuousOn (fun t => Φ t ω f) (Set.Ici 0)
  integral_eq : ∀ f t, 0 ≤ t → ∀ᵐ ω ∂P,
    Φ t ω f = Φ 0 ω f + (∫ s in (0 : ℝ)..t, Φ s ω ((η * ν) • Δ f)) + √(2 * η) * ξ (timeTestFn t f) ω

/-- `⌊Ry⌋ ∈ ℤ⁴`, componentwise.

Copied from `Phi44.floorSite`. -/
def floorSite (R : ℝ) (y : Space) : Site :=
  fun k => ⌊R * y k⌋

/-- The process `t ↦ Rφ(R²t, ⌊R·⌋)` tested against `f` (line 210): `∫ f(y) Rφ(R²t, ⌊Ry⌋) dy` (the paper's `Φ_R(t)[f]`,
line 4935). A Bochner integral: Theorem D states its integrability.

Copied from `Phi44.rescaledTested`. -/
def rescaledTested (φ : ℝ → Ω → Field) (R : ℝ) (f : SchwartzTestFn) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ y : Space, f y * (R * φ (R ^ 2 * t) ω (floorSite R y))

/-- The continuous paths `C([0,∞), E)`, with the compact-open topology (local uniform convergence) and its Borel σ-algebra.

Copied from `Phi44.PathSpace`. -/
def PathSpace (E : Type*) [TopologicalSpace E] : Type _ := C(ℝ≥0, E)

/-- The compact-open topology on paths, or local uniform convergence in time.

Copied from `Phi44.instTopologicalSpacePathSpace`. -/
instance {E : Type*} [TopologicalSpace E] : TopologicalSpace (PathSpace E) :=
  inferInstanceAs (TopologicalSpace C(ℝ≥0, E))

/-- The Borel σ-algebra of the compact-open topology.

Copied from `Phi44.instMeasurableSpacePathSpace`. -/
instance {E : Type*} [TopologicalSpace E] : MeasurableSpace (PathSpace E) := borel _

/-- The path σ-algebra agrees with the Borel σ-algebra.

Copied from `Phi44.instBorelSpacePathSpace`. -/
instance {E : Type*} [TopologicalSpace E] : BorelSpace (PathSpace E) := ⟨rfl⟩

/-- A path `[0,∞) → E` as an element of `PathSpace E`; the constant `0` if it is not continuous. Used only where the statement
asserts that the paths are a.s. continuous, so the default branch is a null event.

Copied from `Phi44.toPath`. -/
def toPath {E : Type*} [TopologicalSpace E] [Zero E] (X : ℝ≥0 → E) : PathSpace E :=
  open Classical in if h : Continuous X then ⟨X, h⟩ else ContinuousMap.const _ 0

/-- The joint path `t ↦ (Rφ(R²t, ⌊R·⌋)[f_j])_j` of the rescaled process tested against `f₁, …, fₙ`.

Copied from `Phi44.rescaledPath`. -/
def rescaledPath (φ : ℝ → Ω → Field) (R : ℝ) {n : ℕ} (f : Fin n → SchwartzTestFn) (ω : Ω) : PathSpace (Fin n → ℝ) :=
  toPath fun t : ℝ≥0 => fun j => rescaledTested φ R (f j) t ω

/-- The joint path `t ↦ (Φ(t)[f_j])_j` of a distribution-valued process tested against `f₁, …, fₙ`.

Copied from `Phi44.testedPath`. -/
def testedPath (Φ : ℝ → Ω → RealDistribution) {n : ℕ} (f : Fin n → SchwartzTestFn) (ω : Ω) : PathSpace (Fin n → ℝ) :=
  toPath fun t : ℝ≥0 => fun j => Φ t ω (f j)

end

/-- Absolute convergence of the integrals defining the Gaussian free-field covariance for Schwartz tests.

Copied from `Phi44.FreeFieldCovarianceIntegrable.Stmt`. -/
def FreeFieldCovarianceIntegrable.Stmt : Prop :=
  ∀ f h : SchwartzTestFn,
    (∀ x : Space, Integrable (fun y : Space => f x * h y / (4 * Real.pi ^ 2 * ‖x - y‖ ^ 2))) ∧
    Integrable (fun x : Space => ∫ y : Space, f x * h y / (4 * Real.pi ^ 2 * ‖x - y‖ ^ 2))

/-! ### The symbol and its coefficients at length `R` -/

section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `𝔼[φ(0,0)φ(t,x)]` for a process `φ` (line 219).

Copied from `Phi44.dynCorrelation`. -/
def dynCorrelation (φ : ℝ → Ω → Field) (P : Measure Ω) (t : ℝ) (x : Site) : ℝ :=
  ∫ ω, φ 0 ω 0 * φ t ω x ∂P

/-- The integrand `e^{-t/R²} ∑ₓ e^{-ip·x} ∂_t𝔼[φ(0,0)φ(t,x)]` of e.AR (line 219), with the right derivative in `t`.

Copied from `Phi44.dynLaplaceIntegrand`. -/
def dynLaplaceIntegrand (φ : ℝ → Ω → Field) (P : Measure Ω) (R : ℝ) (p : Fin 4 → ℝ) (t : ℝ) : ℂ :=
  (Real.exp (-t / R ^ 2) : ℂ) *
    ∑' x : Site, Complex.exp (-(Complex.I * (momentumDot p x : ℂ))) *
      (derivWithin (fun s => dynCorrelation φ P s x) (Set.Ici 0) t : ℂ)

/-- `1/𝒜_R(p) = −∫₀^∞ e^{-t/R²} ∑ₓ e^{-ip·x} ∂_t𝔼[φ(0,0)φ(t,x)] dt` (e.AR, line 219). The sum converges absolutely and the
integral exists by Lemma 13.3 (`l.kernel`); asserted by `SymbolWellDefined`.

Copied from `Phi44.dynSymbolInv`. -/
def dynSymbolInv (φ : ℝ → Ω → Field) (P : Measure Ω) (R : ℝ) (p : Fin 4 → ℝ) : ℂ :=
  -∫ t in Set.Ioi (0 : ℝ), dynLaplaceIntegrand φ P R p t

/-- The symbol `𝒜_R(p)` of the dynamics (e.AR, line 219). Complex-valued as in the paper's formula; it is real by Lemma 13.8
(`l.analytic`).

Copied from `Phi44.dynSymbol`. -/
def dynSymbol (φ : ℝ → Ω → Field) (P : Measure Ω) (R : ℝ) (p : Fin 4 → ℝ) : ℂ :=
  (dynSymbolInv φ P R p)⁻¹

/-- The mobility `η(R)` at length `R` (e.nuR, line 223): `p = 0` in `𝒜_R(p) = η(R)^{-1}R^{-2} + ν(R)|p|² + O_R(|p|⁴)` gives
`η(R) = (R²𝒜_R(0))^{-1}`.

Copied from `Phi44.dynMobilityAt`. -/
def dynMobilityAt (φ : ℝ → Ω → Field) (P : Measure Ω) (R : ℝ) : ℂ :=
  ((R : ℂ) ^ 2 * dynSymbol φ P R 0)⁻¹

/-- The stiffness `ν(R)`, the coefficient of `|p|²` in the expansion of `𝒜_R(p)` at zero (line 223).

Copied from `Phi44.dynStiffnessAt`. -/
def dynStiffnessAt (φ : ℝ → Ω → Field) (P : Measure Ω) (R : ℝ) : ℂ :=
  limUnder (𝓝[≠] (0 : Fin 4 → ℝ)) fun p => (dynSymbol φ P R p - dynSymbol φ P R 0) / ((euclidNorm p : ℂ) ^ 2)

/-- The correlations in `𝒜_R` are integrable and differentiable at positive times, the differentiated sum
converges absolutely, its Laplace integral exists, `1/𝒜_R(p)` is real and positive, and the limit defining `ν(R)` exists.

Copied from `Phi44.SymbolWellDefined`. -/
structure SymbolWellDefined (φ : ℝ → Ω → Field) (P : Measure Ω) (R : ℝ) : Prop where
  integrable_correlation : ∀ t : ℝ, 0 ≤ t → ∀ x : Site, Integrable (fun ω => φ 0 ω 0 * φ t ω x) P
  differentiableAt_correlation : ∀ t : ℝ, 0 < t → ∀ x : Site,
    DifferentiableAt ℝ (fun s => dynCorrelation φ P s x) t
  summable_deriv : ∀ t : ℝ, 0 < t → Summable fun x : Site => |deriv (fun s => dynCorrelation φ P s x) t|
  integrableOn_laplace : ∀ p : Fin 4 → ℝ, IntegrableOn (dynLaplaceIntegrand φ P R p) (Set.Ioi 0)
  inv_real_pos : ∀ p : Fin 4 → ℝ, (dynSymbolInv φ P R p).im = 0 ∧ 0 < (dynSymbolInv φ P R p).re
  tendsto_stiffnessAt : Tendsto (fun p => (dynSymbol φ P R p - dynSymbol φ P R 0) / ((euclidNorm p : ℂ) ^ 2))
    (𝓝[≠] (0 : Fin 4 → ℝ)) (𝓝 (dynStiffnessAt φ P R))

end

/-! ### Statements -/

/-- **Theorem D (Equilibrium dynamics)**, line 209 of `paper/phi44.tex`.
For sufficiently small `g`, the critical dynamics rescaled as `t ↦ Rφ(R²t, ⌊R·⌋)` and tested against finitely many
Schwartz functions converge jointly in law, locally uniformly in time, to the linear dynamics with mobility `η_∞` and
stiffness `ν_∞`. Their product is less than one, and `η_∞ = 1 − log(4/3)g/(8π²) + o(g)` as `g ↓ 0`.

Copied from `Phi44.EquilibriumDynamics.Stmt`. -/
def TheoremD : Prop :=
  ∃ g₀ > (0 : ℝ),
    (∀ g ∈ Set.Ioo 0 g₀,
      CriticalLawWellDefined g ∧ StiffnessDefined g ∧ 0 < criticalMobility g ∧
      criticalMobility g * stiffness g < 1 ∧ FreeFieldCovarianceIntegrable.Stmt ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field),
        IsProbabilityMeasure P ∧ IsCriticalLangevin g ξ φ P) ∧
      (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (ξ' : (ℝ × Space → ℝ) → Ω' → ℝ)
          (Φ : ℝ → Ω' → RealDistribution),
        IsProbabilityMeasure P' ∧ IsLinearSolution (criticalMobility g) (stiffness g) ξ' Φ P') ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (ξ' : (ℝ × Space → ℝ) → Ω' → ℝ) (Φ : ℝ → Ω' → RealDistribution),
        IsLinearSolution (criticalMobility g) (stiffness g) ξ' Φ P' →
      ∀ (n : ℕ) (f : Fin n → SchwartzTestFn),
        (∀ R : ℝ, 0 < R → ∀ j, ∀ᵐ ω ∂P,
          (∀ t : ℝ, 0 ≤ t → Integrable (fun y : Space => f j y * (R * φ (R ^ 2 * t) ω (floorSite R y)))) ∧
          Continuous fun t : ℝ≥0 => rescaledTested φ R (f j) t ω) ∧
        TendstoInDistribution (fun R : Set.Ioi (0 : ℝ) => rescaledPath φ R f) atTop (testedPath Φ f)
          (fun _ => P) P') ∧
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), δ ≤ g₀ ∧ ∀ g ∈ Set.Ioo 0 δ,
      |criticalMobility g - (1 - Real.log (4 / 3) / (8 * Real.pi ^ 2) * g)| ≤ ε * g

/-- **Theorem E (Approximate Gaussian integration by parts)**, line 254 of `paper/phi44.tex`.
For sufficiently small `g` and every `R ≥ 1`, the mean gradient on the range of the spectral projection of `ℬ` on
`[0,R⁻²]` satisfies `R‖𝔼[∂F]‖ ≤ C(g⁻¹ + log R)⁻¹‖F‖`. On the domain of `∂`, the two inequalities comparing
`𝔼[∂F]`, `∂ΠF`, and `∂F` hold with optimal constants `η_∞⁻¹ − 1` and `η_∞⁻¹`.

Copied from `Phi44.ApproxGaussianIBP.Stmt`. -/
def TheoremE : Prop :=
  ∃ C : ℝ, ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀,
    CriticalLawWellDefined g ∧ 0 < criticalMobility g ∧
    ∃ _ : IsProbabilityMeasure (criticalLaw g),
      GradientClosable (criticalLaw g) ∧
      (∀ F V, (F, V) ∈ gradGraph (criticalLaw g) → linearPart (criticalLaw g) F ∈ gradDomain (criticalLaw g)) ∧
      (∀ R : ℝ, 1 ≤ R → ∀ F : L2 (criticalLaw g), InSlowSpectralRange (criticalLaw g) (R ^ 2)⁻¹ F →
        ∀ V, (F, V) ∈ gradGraph (criticalLaw g) →
          R * ‖meanGrad (criticalLaw g) V‖ ≤ C * (g⁻¹ + Real.log R)⁻¹ * ‖F‖) ∧
      (∀ F V W, (F, V) ∈ gradGraph (criticalLaw g) → (linearPart (criticalLaw g) F, W) ∈ gradGraph (criticalLaw g) →
        ‖Lp.const 2 (criticalLaw g) (meanGrad (criticalLaw g) V) - W‖ ^ 2 ≤
            ((criticalMobility g)⁻¹ - 1) * ‖centredField (criticalLaw g) V‖ ^ 2 ∧
          ‖W‖ ^ 2 ≤ (criticalMobility g)⁻¹ * ‖V‖ ^ 2) ∧
      (∀ c < (criticalMobility g)⁻¹ - 1, ∃ F V W, (F, V) ∈ gradGraph (criticalLaw g) ∧
        (linearPart (criticalLaw g) F, W) ∈ gradGraph (criticalLaw g) ∧
        c * ‖centredField (criticalLaw g) V‖ ^ 2 <
          ‖Lp.const 2 (criticalLaw g) (meanGrad (criticalLaw g) V) - W‖ ^ 2) ∧
      (∀ c < (criticalMobility g)⁻¹, ∃ F V W, (F, V) ∈ gradGraph (criticalLaw g) ∧
        (linearPart (criticalLaw g) F, W) ∈ gradGraph (criticalLaw g) ∧ c * ‖V‖ ^ 2 < ‖W‖ ^ 2)

/-- **Proposition 1.3 (Stiffness and mobility at length `R`)**, line 229 of `paper/phi44.tex`.
At each sufficiently small `g`, as `R → ∞`, the stiffness is
`ν(R) = ν_∞(1 − 1/(54 log R) + o(1/log R))` and the mobility is
`η(R) = η_∞(1 + log(4/3)/(9 log R) + o(1/log R))`.

Copied from `Phi44.FiniteLengthStiffnessMobility.Stmt`. -/
def Proposition13 : Prop :=
  ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀,
    CriticalObjectsWellDefined g ∧ 0 < criticalMobility g ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field),
      IsProbabilityMeasure P ∧ IsCriticalLangevin g ξ φ P) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      (∀ R : ℝ, 0 < R → SymbolWellDefined φ P R) ∧
      (fun R : ℝ => dynStiffnessAt φ P R - (stiffness g : ℂ) * ((1 - 1 / (54 * Real.log R) : ℝ) : ℂ))
          =o[atTop] (fun R : ℝ => 1 / Real.log R) ∧
      (fun R : ℝ => dynMobilityAt φ P R -
          (criticalMobility g : ℂ) * ((1 + Real.log (4 / 3) / (9 * Real.log R) : ℝ) : ℂ))
          =o[atTop] (fun R : ℝ => 1 / Real.log R)

/-- Theorem D, Theorem E, and Proposition 1.3, in that order. -/
theorem main : TheoremD ∧ TheoremE ∧ Proposition13 := sorry

end Phi44Comparator.Dynamics
